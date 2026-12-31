/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.Semi
public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.Stable
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogHolder
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer

/-!
# Theorem 2.3.1, relative to regularity and to the non-coexistence step (internal)

Lam–Lou, Theorem 2.3.1 (p. 51), assembly. For data `D : T1Data Ω`
and `d₂ ∈ (d₁, d₁ + ε₀)` with `λ(d₂, c) < λ(d₁, c)` (`T1Data.exists_lt`):

* `E₁ = (ũ, 0)` is a fixed point of the period map (`T1Data.semi`), linearly unstable
  (`T1Data.instab`);
* if (2.35) has no coexistence fixed point (`T1Data.NoCoexNear`, the book's step 5, proved
  in `CoexConv`), the global stability criterion `NeuSys.gas_of_e3` gives the global asymptotic
  stability of `E₂ = (0, ṽ)` for every classical representative of the periodic state `ṽ`;
* the classical regularity of `ṽ` is the regularity input, hypothesis `hE4`.

Statements:

* `T1Data.NoCoexNear D`: there is `ε₀ > 0` such that for `d₁ < d₂ < d₁ + ε₀` the period map of
  (2.35) (`τ = 1`, diffusions `(d₁, d₂)`, growth rate `m`) has no fixed point in `D` with both
  components nonzero;
* `T1Data.thm_2_3_1_of_data`: for one data set `D`, `hE4` (classical regularity of the
  semi-trivial periodic states `(0, Θ)` for `d₂ > d₁`) and `D.NoCoexNear` give exactly the
  conclusion of the statement `lamlou_thm_2_3_1`;
* `thm_2_3_1_rel`: the same, with the data of `exists_t1Data`, relative to `hE4` and to
  `NoCoexNear` for all data.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.thm_2_3_1_of_data`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.thm_2_3_1_rel`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2 ReactionDiffusionLib.LamLou.Internal.Ch02Dyn
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

namespace T1Data

variable {Ω : Set E} (D : T1Data Ω)

/-- **No coexistence near `d₁`** (book p. 52, step 5): for
`d₁ < d₂ < d₁ + ε₀`, every fixed point of the period map of (2.35) (`τ = 1`, diffusions
`(d₁, d₂)`, growth rate `m`) in `D` has a vanishing component. -/
@[expose] def NoCoexNear (hN : 0 < N) : Prop :=
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ d₂ : ℝ, D.d₁ < d₂ → d₂ < D.d₁ + ε₀ →
    ∀ P : NeuSys hN Ω ![D.d₁ / 1, d₂], ∀ x ∈ P.D,
      P.pmap ![1 / 1, 1] D.m x = x → x 0 = 0 ∨ x 1 = 0

/-- The regularity input for the data `D`: a nonnegative, continuous, `1`-periodic periodic strong
solution `Θ` of `Θ_t − d₂ΔΘ = Θ(m − Θ)` (Neumann), `d₂ > d₁`, is a classical solution of (2.35)
as `(0, Θ)`. -/
@[expose] def E4Hyp : Prop :=
  ∀ d₂ : ℝ, D.d₁ < d₂ → ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
    (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
    IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d₂ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun X => D.m X - Θ X) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
    IsCompetitionNeumannSolution Ω 1 D.d₁ d₂ D.m 0 Θ

/-- **Theorem 2.3.1 for the data `D`, relative to regularity and to the non-coexistence step.** -/
theorem thm_2_3_1_of_data (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) (hE4 : D.E4Hyp)
    (hnoco : D.NoCoexNear hN) :
    ∃ (m : E × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V := by
  obtain ⟨ε₀, hε₀, hnc⟩ := hnoco
  obtain ⟨d₂, hd₁₂, hd₂ε, hlt⟩ := D.exists_lt hε₀
  have hd₂ : 0 < d₂ := D.hd₁.trans hd₁₂
  have hd' : ∀ i, 0 < (![D.d₁ / 1, d₂] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · simpa using D.hd₁
    · exact hd₂
  obtain ⟨P⟩ := exists_neuSys hN hΩ hd'
  have := P.compactSpace
  have hc : CompCoef Ω ![1 / 1, 1] D.m := ⟨fun i => by
    fin_cases i
    · norm_num
    · exact zero_le_one, D.m_cont, D.m_per⟩
  have hd0 : (![D.d₁ / 1, d₂] : Fin 2 → ℝ) 0 = D.d₁ := by simp
  have hσ0 : (![1 / 1, 1] : Fin 2 → ℝ) 0 = 1 := by simp
  have hσ1 : (![1 / 1, 1] : Fin 2 → ℝ) 1 = 1 := by simp
  obtain ⟨hθD, hθfix, hθne, Θ, hΘu, hΘeq⟩ := D.semi hΩ P hd0 hσ0 hc
  obtain ⟨μ, hμ, ψ, hψ, hψpos⟩ := D.instab hΩ.isOpen hd₂ hlt hσ1 hΘeq
  obtain ⟨θv, hθvD, hθvfix, hθvpos, hgas⟩ := P.gas_of_e3 hΩ one_pos hd' hc hθD hθfix hθne hΘu hμ
    hψ hψpos (hnc d₂ hd₁₂ hd₂ε P)
  -- the state `E₂ = (0, Θ_v)` (periodic strong solution, through the species exchange)
  have hsw : sw (![0, θv] : Fin 2 → C(closure Ω, ℝ)) = ![θv, 0] := sw_vec _ _
  have hmem : (![θv, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.swap.D := by
    have := (P.mem_swap_D (x := ![0, θv])).2 hθvD
    rwa [hsw] at this
  have hfix' : P.swap.pmap (sw ![1 / 1, 1]) D.m ![θv, 0] = ![θv, 0] := by
    have := P.pmap_swap hc hθvD
    rwa [hsw, hθvfix, hsw] at this
  obtain ⟨V, hVc, hVp, hV0, hVn, -, hVs⟩ :=
    P.swap.exists_periodic_of_fix hΩ (hd' 1) hc.swap hmem hfix'
  have hVs' : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => d₂ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => D.m X - V X)
      (fun X => -inwardUnitNormal Ω X.1) 0 V (fun _ => 0) := by
    refine Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => ?_) hVs hΩ.isOpen
    simp only [sw, rev_zero_two, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
  have hV := hE4 d₂ hd₁₂ V hVc hVp hVn hVs'
  have hV0' : ∀ y : closure Ω, V ((y : E), 0) = θv y := fun y => by
    rw [hV0 y]
  have hVper : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t) :=
    fun x _ t _ => hVp x t
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hpos := P.traj_pos_of_classical hΩ one_pos hd' hc hV
    (fun x hx => ⟨le_rfl, hVn _ ⟨hx, mem_univ _⟩⟩) 1
    ⟨x₀, subset_closure hx₀, by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hV0' ⟨x₀, subset_closure hx₀⟩]; exact (hθvpos _).ne'⟩
  -- Hölder continuity of `m`
  obtain ⟨Kc, hKc⟩ := D.hchol
  obtain ⟨Kφ, hKφ⟩ := P.holder_of_periodicStrong D.hφ D.hφc D.hφper
  refine ⟨D.m, D.d₁, d₂, D.hd₁, hd₁₂, D.m_cont,
    ⟨1 / 3, _, by norm_num, by norm_num, holderOnWith_add_const_mul hKc hKφ _ _⟩, D.m_pos,
    fun x _ t => D.m_per x t, V, fun X hX => ?_, hVper, hV, hgas V hV hV0' hVper⟩
  have h := hpos X hX
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  have e : X + ((0 : E), (1 : ℝ)) = (X.1, X.2 + 1) := Prod.ext (add_zero _) rfl
  rwa [e, hVp] at h

end T1Data

/-- **Theorem 2.3.1, relative to regularity and to the non-coexistence step** (for the data
of `exists_t1Data`); otherwise exactly the conclusion of the statement `lamlou_thm_2_3_1`. -/
theorem thm_2_3_1_rel (hN : 1 ≤ N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    (hE4 : ∀ D : T1Data Ω, D.E4Hyp) (hnoco : ∀ D : T1Data Ω, D.NoCoexNear hN) :
    ∃ (m : E × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V := by
  obtain ⟨D⟩ := exists_t1Data hN hΩ
  exact D.thm_2_3_1_of_data hN hΩ (hE4 D) (hnoco D)

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
