/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.Main
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.CoexPer
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Instab
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogUnique

/-!
# Theorem 2.3.1: reduction of the non-coexistence step (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5 of the proof). The book argues by
contradiction: for coexistence states `(u_k, v_k)` with `d₂ = d₁ + ε_k`, `ε_k → 0`, both
`u_k` and `v_k` are positive eigenfunctions, so `λ(d₁, q_k) = λ(d₁ + ε_k, q_k) = 0` for
`q_k = m − u_k − v_k`; compactness gives `u_k + v_k → ũ`, i.e. `q_k → c + λ(d₁, c)`; the mean
value theorem and the continuity of `∂_d λ` in `(d, q)` give `∂_d λ(d₁, c) = 0`, a
contradiction. We split this into two precise statements:

* `T1Data.EigGap D` (consequence of the joint `C¹` dependence of `λ(d, q)`): for `q`
  uniformly close to `c + λ(d₁, c)` on `Ω̄ × [0, 1]` and `d₁ < d₂ < d₁ + ρ`,
  `λ(d₂, q) < λ(d₁, q)`;
* `T1Data.CoexConv D` (compactness of coexistence states): periodic coexistence states
  `(U, V)` for `d₂ ↓ d₁` satisfy `U + V → ũ = η φ₁` uniformly on `Ω̄ × [0, 1]`;

and prove:

* `IsCoexPair`, `NeuSys.exists_coexPair` (a coexistence fixed point of the period map gives a
  periodic strong coexistence state), `IsCoexPair.isTauEig_zero` (`λ(d₁, q) = λ(d₂, q) = 0`);
* `T1Data.noCoexNear_of`: `EigGap` and `CoexConv` give `NoCoexNear`;
* `thm_2_3_1_rel'`: Theorem 2.3.1 relative to the regularity input `hE4` (classical regularity
  of the semi-trivial periodic state), `EigGap` and `CoexConv`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.noCoexNear_of`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.thm_2_3_1_rel'`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Periodic coexistence states** of (2.35) with `τ = 1`, diffusions `(d₁, d₂)`: `U, V ≥ 0`
continuous and `1`-periodic on `Ω̄ × ℝ`, both nonzero at `t = 0`, periodic strong solutions of
`U_t − d₁ΔU = U(m − U − V)`, `V_t − d₂ΔV = V(m − U − V)` (Neumann). -/
@[expose] def IsCoexPair (Ω : Set E) (d₁ d₂ : ℝ) (m U V : E × ℝ → ℝ) : Prop :=
  ContinuousOn U (closure Ω ×ˢ univ) ∧ ContinuousOn V (closure Ω ×ˢ univ) ∧
    (∀ x t, U (x, t + 1) = U (x, t)) ∧ (∀ x t, V (x, t + 1) = V (x, t)) ∧
    (∀ X ∈ closure Ω ×ˢ univ, 0 ≤ U X) ∧ (∀ X ∈ closure Ω ×ˢ univ, 0 ≤ V X) ∧
    (∃ y ∈ closure Ω, U (y, 0) ≠ 0) ∧ (∃ y ∈ closure Ω, V (y, 0) ≠ 0) ∧
    IsPeriodicParabolicStrongSolution Ω 1 (constA N d₁) 0 (fun X => m X - U X - V X)
      (fun X => -inwardUnitNormal Ω X.1) 0 U (fun _ => 0) ∧
    IsPeriodicParabolicStrongSolution Ω 1 (constA N d₂) 0 (fun X => m X - U X - V X)
      (fun X => -inwardUnitNormal Ω X.1) 0 V (fun _ => 0)

/-- **A coexistence fixed point gives a periodic coexistence state.** -/
theorem NeuSys.exists_coexPair {hN : 0 < N} {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (P : NeuSys hN Ω ![d₁ / 1, d₂])
    {m : E × ℝ → ℝ} (hc : CompCoef Ω ![1 / 1, 1] m) {z : Fin 2 → C(closure Ω, ℝ)}
    (hz : z ∈ P.D) (hfix : P.pmap ![1 / 1, 1] m z = z) (h0 : z 0 ≠ 0) (h1 : z 1 ≠ 0) :
    ∃ U V : E × ℝ → ℝ, IsCoexPair Ω d₁ d₂ m U V := by
  have hd' : ∀ i, 0 < (![d₁ / 1, d₂] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · simpa using hd₁
    · exact hd₂
  obtain ⟨Θ, hΘ⟩ := P.exists_periodic_of_fix_pair hΩ hd' hc hz hfix
  obtain ⟨c0, p0, i0, n0, s0⟩ := hΘ 0
  obtain ⟨c1, p1, i1, n1, s1⟩ := hΘ 1
  have hne : ∀ i, z i ≠ 0 → ∃ y ∈ closure Ω, Θ i (y, 0) ≠ 0 := fun i hi => by
    obtain ⟨y, hy⟩ := NeuSys.exists_ne_zero_of_ne hi
    exact ⟨y, y.2, by rw [(hΘ i).2.2.1 y]; exact hy⟩
  have e0 : (![d₁ / 1, d₂] : Fin 2 → ℝ) 0 = d₁ := by simp
  have e1 : (![d₁ / 1, d₂] : Fin 2 → ℝ) 1 = d₂ := by simp
  rw [e0] at s0
  rw [e1] at s1
  refine ⟨Θ 0, Θ 1, c0, c1, p0, p1, n0, n1, hne 0 h0, hne 1 h1,
    Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => ?_) s0 hΩ.isOpen,
    Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => ?_) s1 hΩ.isOpen⟩
  · simp
  · simp

/-- **Both principal eigenvalues vanish at a coexistence state**:
`λ(d₁, m − U − V) = λ(d₂, m − U − V) = 0`. -/
theorem IsCoexPair.isTauEig_zero {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {m U V : E × ℝ → ℝ} (hm : ContinuousOn m (closure Ω ×ˢ univ))
    (hmper : ∀ x t, m (x, t + 1) = m (x, t)) (h : IsCoexPair Ω d₁ d₂ m U V) :
    IsTauEig Ω 1 d₁ (fun X => m X - U X - V X) 0 ∧
      IsTauEig Ω 1 d₂ (fun X => m X - U X - V X) 0 := by
  obtain ⟨cU, cV, pU, pV, nU, nV, neU, neV, sU, sV⟩ := h
  have sU' : IsPeriodicParabolicStrongSolution Ω 1 (constA N d₁) 0
      (fun X => 1 * ((m X - V X) - U X)) (fun X => -inwardUnitNormal Ω X.1) 0 U (fun _ => 0) :=
    Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => by ring) sU hΩ.isOpen
  have sV' : IsPeriodicParabolicStrongSolution Ω 1 (constA N d₂) 0
      (fun X => 1 * ((m X - U X) - V X)) (fun X => -inwardUnitNormal Ω X.1) 0 V (fun _ => 0) :=
    Ch02Thm232.isPeriodicStrong_congr_c (fun X _ => by ring) sV hΩ.isOpen
  have hU := NeuSys.isTauEig_zero_of_periodic hΩ (m := fun X => m X - V X) hd₁ (hm.sub cV)
    (fun x t => by simp only [hmper, pV]) cU pU nU neU sU'
  have hV := NeuSys.isTauEig_zero_of_periodic hΩ (m := fun X => m X - U X) hd₂ (hm.sub cU)
    (fun x t => by simp only [hmper, pU]) cV pV nV neV sV'
  exact ⟨Ch02Thm232.isTauEig_congr hU fun X => by ring,
    Ch02Thm232.isTauEig_congr hV fun X => by ring⟩

namespace T1Data

variable {Ω : Set E} (D : T1Data Ω)

/-- **Consequence of the joint `C¹` dependence of `λ(d, q)`**: there is `ρ > 0` such that
`λ(d₂, q) < λ(d₁, q)` whenever `q` is continuous, `1`-periodic, within `ρ` of `c + λ(d₁, c)` on
`Ω̄ × [0, 1]`, and `d₁ < d₂ < d₁ + ρ`. -/
@[expose] def EigGap : Prop :=
  ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : E × ℝ → ℝ, ContinuousOn q (closure Ω ×ˢ univ) →
    (∀ x t, q (x, t + 1) = q (x, t)) →
    (∀ X ∈ closure Ω ×ˢ Icc 0 1, |q X - (D.c X + D.lam D.d₁)| < ρ) →
    ∀ d₂ : ℝ, D.d₁ < d₂ → d₂ < D.d₁ + ρ → ∀ l₁ l₂ : ℝ,
      IsTauEig Ω 1 D.d₁ q l₁ → IsTauEig Ω 1 d₂ q l₂ → l₂ < l₁

/-- **Compactness of coexistence states**: periodic coexistence states for `d₂ ↓ d₁`
satisfy `U + V → ũ = η φ₁` uniformly on `Ω̄ × [0, 1]`. -/
@[expose] def CoexConv : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ ε : ℝ, 0 < ε ∧ ∀ d₂ : ℝ, D.d₁ < d₂ → d₂ < D.d₁ + ε →
    ∀ U V : E × ℝ → ℝ, IsCoexPair Ω D.d₁ d₂ D.m U V →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, |U X + V X - D.η * D.φ X| < ρ

/-- **`EigGap` and `CoexConv` give `NoCoexNear`** (the book's step 5). -/
theorem noCoexNear_of (hN : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) (he : D.EigGap)
    (hf : D.CoexConv) : D.NoCoexNear hN := by
  obtain ⟨ρ, hρ, hgap⟩ := he
  obtain ⟨ε, hε, hconv⟩ := hf ρ hρ
  refine ⟨min ρ ε, lt_min hρ hε, fun d₂ h1 h2 P z hz hfix => ?_⟩
  by_contra hco
  push Not at hco
  obtain ⟨hz0, hz1⟩ := hco
  have hd₂ : 0 < d₂ := D.hd₁.trans h1
  have hc : CompCoef Ω ![1 / 1, 1] D.m := ⟨fun i => by
    fin_cases i
    · norm_num
    · exact zero_le_one, D.m_cont, D.m_per⟩
  obtain ⟨U, V, hUV⟩ := NeuSys.exists_coexPair hΩ D.hd₁ hd₂ P hc hz hfix hz0 hz1
  have hUV' := hUV
  obtain ⟨cU, cV, pU, pV, -⟩ := hUV'
  obtain ⟨e1, e2⟩ := hUV.isTauEig_zero hΩ D.hd₁ hd₂ D.m_cont D.m_per
  have hclose := hconv d₂ h1 (h2.trans_le (add_le_add_right (min_le_right _ _) _)) U V hUV
  have hlt := hgap (fun X => D.m X - U X - V X) ((D.m_cont.sub cU).sub cV)
    (fun x t => by simp only [D.m_per, pU, pV])
    (fun X hX => by
      have h := hclose X hX
      have e : D.m X - U X - V X - (D.c X + D.lam D.d₁) = -(U X + V X - D.η * D.φ X) := by
        simp only [m]; ring
      rw [e, abs_neg]
      exact h)
    d₂ h1 (h2.trans_le (add_le_add_right (min_le_left _ _) _)) 0 0 e1 e2
  exact lt_irrefl _ hlt

end T1Data

/-- **Theorem 2.3.1, relative to the regularity input, `EigGap` and `CoexConv`** (for the data
of `exists_t1Data`); otherwise exactly the conclusion of the statement `lamlou_thm_2_3_1`. -/
theorem thm_2_3_1_rel' (hN : 1 ≤ N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    (hE4 : ∀ D : T1Data Ω, D.E4Hyp) (he : ∀ D : T1Data Ω, D.EigGap)
    (hf : ∀ D : T1Data Ω, D.CoexConv) :
    ∃ (m : E × ℝ → ℝ) (d₁ d₂ : ℝ), 0 < d₁ ∧ d₁ < d₂ ∧
      ContinuousOn m (closure Ω ×ˢ Set.univ) ∧
      (∃ α K : ℝ≥0, 0 < α ∧ α < 1 ∧ HolderOnWith K α m (closure Ω ×ˢ Set.univ)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.univ, 0 < m X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) ∧
      ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω 1 d₁ d₂ m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω 1 d₁ d₂ m 0 V :=
  thm_2_3_1_rel hN hΩ hE4 fun D => D.noCoexNear_of hN hΩ (he D) (hf D)

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
