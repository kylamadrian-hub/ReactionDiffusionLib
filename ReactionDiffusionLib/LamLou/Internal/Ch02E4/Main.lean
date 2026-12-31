/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Main
public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.CoexConv
import ReactionDiffusionLib.LamLou.Internal.Ch02E4.Classical
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.MHolder
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogHolder
import TauCeti.Topology.MetricSpace.Holder

/-!
# Theorems 2.3.1 and 2.3.2 with the classical regularity of the semi-trivial states (internal)

Lam–Lou, §2.3, Theorems 2.3.1 (p. 51) and 2.3.2 (p. 53). Both proofs use that the semi-trivial
periodic states `E₁ = (ũ, 0)` and `E₂ = (0, ṽ)`, obtained as periodic strong solutions of the
logistic equation, are classical solutions of (2.35). This file discharges these
regularity hypotheses (`hE4v_holds`, `hE4u_holds`, `T1Data.e4Hyp`) from
`classical_of_periodicStrong`; the coefficient `m − Θ` (resp. `(m − Θ)/τ`) is `1/3`-Hölder
since `m` is (`C¹` and periodic, resp. `c + λ + ηφ₁` with `c`, `φ₁` Hölder) and `Θ` is (periodic
strong solutions are `1/3`-Hölder, `NeuSys.holder_of_periodicStrong`).

The resulting theorems `thm_2_3_2_internal` and `thm_2_3_1_internal` have exactly the types of
the statements `lamlou_thm_2_3_2` and `lamlou_thm_2_3_1`. For `N = 0` the
non-separability hypothesis of Theorem 2.3.2 fails (`Ch02Thm232.sep_dim_zero`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.hE4v_holds`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.hE4u_holds`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.T1Data.e4Hyp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.thm_2_3_2_internal`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.thm_2_3_1_internal`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02E4

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2 ReactionDiffusionLib.LamLou.Internal.Ch02Thm231
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Division by a positive constant preserves Hölder continuity. -/
theorem holderOnWith_div_const {s : Set (E × ℝ)} {K α : ℝ≥0} {f : E × ℝ → ℝ}
    (hf : HolderOnWith K α f s) {τ : ℝ} (hτ : 0 < τ) :
    HolderOnWith (K / τ.toNNReal) α (fun X => f X / τ) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    have h := hf.dist_le hx hy
    rw [Real.dist_eq] at h ⊢
    rw [← sub_div, abs_div, abs_of_pos hτ, NNReal.coe_div, Real.coe_toNNReal _ hτ.le,
      div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right h hτ.le

/-- Multiplication of `a − (d/τ) S = (r/τ) θ` by `τ`. -/
theorem mul_sub_eq_of_div {τ d a S r θ : ℝ} (hτ : τ ≠ 0) (h : a - d / τ * S = r / τ * θ) :
    τ * a - d * S = θ * r := by
  have e : τ * a - d * S = τ * (a - d / τ * S) := by field_simp
  rw [e, h]
  field_simp

/-- Periodic strong solutions are `1/3`-Hölder on `Ω̄ × ℝ` (any standing data `NeuSys`). -/
theorem holder_of_periodicStrong' (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E} {c p0 Θ f : E × ℝ → ℝ}
    (hΘ : IsPeriodicParabolicStrongSolution Ω 1 a b c p p0 Θ f)
    (hΘc : ContinuousOn Θ (closure Ω ×ˢ univ)) (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t)) :
    ∃ K : ℝ≥0, HolderOnWith K (1 / 3 : ℝ≥0) Θ (closure Ω ×ˢ univ) := by
  obtain ⟨P⟩ := exists_neuSys hN hΩ (d := fun _ => 1) fun _ => one_pos
  exact P.holder_of_periodicStrong hΘ hΘc hΘp

/-- **Regularity of `ṽ`** (Theorem 2.3.2): a nonnegative, continuous, `1`-periodic periodic strong
solution `Θ` of `Θ_t − dΔΘ = Θ(m − Θ)` (Neumann) gives the classical solution `(0, Θ)` of
(2.35). -/
theorem hE4v_holds (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ}
    (hd : 0 < d) {m : E × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) :
    ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
      IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun X => m X - Θ X) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
      IsCompetitionNeumannSolution Ω τ d d m 0 Θ := by
  intro Θ hc hp _ hs
  have hΩo := hΩ.isOpen
  have hsub : Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ := prod_mono subset_closure subset_rfl
  obtain ⟨KΘ, hKΘ⟩ := holder_of_periodicStrong' hN hΩ hs hc hp
  obtain ⟨Km, hKm⟩ := Ch02Thm232.holderOnWith_of_contDiffOn hΩ (hm.of_le one_le_two) hmper
    (α := 1 / 3) (by norm_num) (by rw [← NNReal.coe_le_coe]; norm_num)
  obtain ⟨hcont, h21, heq, hsb, hsp⟩ := classical_of_periodicStrong hΩo hd
    (c := fun X => m X - Θ X)
    ((hm.continuousOn.sub hc).mono hsub)
    (fun x hx t => by simp only [hmper x (subset_closure hx) t, hp])
    ⟨_, (hKm.sub hKΘ).mono hsub⟩ hc hp ⟨_, hKΘ.mono hsub⟩ hs
  refine isCompetitionNeumannSolution_zero_left hΩo hcont h21 (fun X hX => ?_) hsb hsp
  rw [heq X hX]
  ring

/-- **Regularity of `ũ`** (Theorem 2.3.2): a nonnegative, continuous, `1`-periodic periodic strong
solution `Θ` of `Θ_t − (d/τ)ΔΘ = Θ(m − Θ)/τ` (Neumann) gives the classical solution `(Θ, 0)`
of (2.35). -/
theorem hE4u_holds (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ}
    (hτ : 0 < τ) (hd : 0 < d) {m : E × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) :
    ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
      IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => (m X - Θ X) / τ)
        (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
      IsCompetitionNeumannSolution Ω τ d d m Θ 0 := by
  intro Θ hc hp _ hs
  have hΩo := hΩ.isOpen
  have hsub : Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ := prod_mono subset_closure subset_rfl
  obtain ⟨KΘ, hKΘ⟩ := holder_of_periodicStrong' hN hΩ hs hc hp
  obtain ⟨Km, hKm⟩ := Ch02Thm232.holderOnWith_of_contDiffOn hΩ (hm.of_le one_le_two) hmper
    (α := 1 / 3) (by norm_num) (by rw [← NNReal.coe_le_coe]; norm_num)
  obtain ⟨hcont, h21, heq, hsb, hsp⟩ := classical_of_periodicStrong hΩo (div_pos hd hτ)
    (c := fun X => (m X - Θ X) / τ)
    (((hm.continuousOn.sub hc).div_const τ).mono hsub)
    (fun x hx t => by simp only [hmper x (subset_closure hx) t, hp])
    ⟨_, (holderOnWith_div_const (hKm.sub hKΘ) hτ).mono hsub⟩ hc hp ⟨_, hKΘ.mono hsub⟩ hs
  refine isCompetitionNeumannSolution_zero_right hΩo hcont h21 (fun X hX => ?_) hsb hsp
  have h := heq X hX
  rw [Ch02Thm232.nonDivergenceOp_smul_one] at h ⊢
  exact mul_sub_eq_of_div hτ.ne' h

namespace T1Data

/-- **Regularity for the data of Theorem 2.3.1**: for `d₂ > d₁`, a nonnegative, continuous,
`1`-periodic periodic strong solution `Θ` of `Θ_t − d₂ΔΘ = Θ(m − Θ)` (Neumann) gives the
classical solution `(0, Θ)` of (2.35). -/
theorem e4Hyp (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) (D : T1Data Ω) :
    D.E4Hyp := by
  intro d₂ hd₂ Θ hc hp _ hs
  have hΩo := hΩ.isOpen
  have hsub : Ω ×ˢ (univ : Set ℝ) ⊆ closure Ω ×ˢ univ := prod_mono subset_closure subset_rfl
  obtain ⟨KΘ, hKΘ⟩ := holder_of_periodicStrong' hN hΩ hs hc hp
  obtain ⟨Kφ, hKφ⟩ := holder_of_periodicStrong' hN hΩ D.hφ D.hφc D.hφper
  obtain ⟨Kc, hKc⟩ := D.hchol
  have hKm := holderOnWith_add_const_mul hKc hKφ (D.lam D.d₁) D.η
  obtain ⟨hcont, h21, heq, hsb, hsp⟩ := classical_of_periodicStrong hΩo (D.hd₁.trans hd₂)
    (c := fun X => D.m X - Θ X)
    ((D.m_cont.sub hc).mono hsub) (fun x _ t => by simp only [D.m_per, hp])
    ⟨_, (hKm.sub hKΘ).mono hsub⟩ hc hp ⟨_, hKΘ.mono hsub⟩ hs
  refine isCompetitionNeumannSolution_zero_left hΩo hcont h21 (fun X hX => ?_) hsb hsp
  rw [heq X hX]
  ring

end T1Data

/-- **Lam–Lou, Theorem 2.3.2** (p. 53), with the classical regularity of the semi-trivial
states discharged. The type is exactly that of the statement `lamlou_thm_2_3_2`. -/
theorem thm_2_3_2_internal {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) {m : E × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hmint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t))
    (hsep : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x) :
    (1 < τ → ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m 0 V) ∧
      (τ < 1 → ∃ U : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < U X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → U (x, t + 1) = U (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m U 0 ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m U 0) := by
  obtain rfl | hN := Nat.eq_zero_or_pos N
  · exact absurd Ch02Thm232.sep_dim_zero hsep
  exact Ch02Thm232.thm_2_3_2_rel hΩ hτ hd hm hmper hmint hsep
    (hE4v_holds hN hΩ hd hm hmper) (hE4u_holds hN hΩ hτ hd hm hmper)

/-- **Lam–Lou, Theorem 2.3.1** (p. 51), with the classical regularity of the semi-trivial
state discharged. The type is exactly that of the statement `lamlou_thm_2_3_1`. -/
theorem thm_2_3_1_internal (hN : 1 ≤ N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ (m : E × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V :=
  thm_2_3_1_rel_E4 hN hΩ fun D => T1Data.e4Hyp hN hΩ D

end ReactionDiffusionLib.LamLou.Internal.Ch02E4

end
