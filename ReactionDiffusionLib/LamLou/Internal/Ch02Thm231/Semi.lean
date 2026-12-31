/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.Data
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PerSol
import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer

/-!
# Theorem 2.3.1: the semi-trivial state `E₁` and its instability (internal)

Lam–Lou, Theorem 2.3.1 (p. 51), the semi-trivial state, for data `D : T1Data Ω` and any second
diffusion rate `d₂` (period map of (2.35) with `τ = 1`: `P : NeuSys hN Ω d` with `d 0 = d₁`,
`σ 0 = σ 1 = 1`).

* `T1Data.sol_u`: `(ũ, 0) = (η φ₁, 0)` solves the competition system on `[0, 1]`;
* `T1Data.fix_u`: `(ũ(·, 0), 0)` is a fixed point of the period map;
* `T1Data.semi`: the periodic state `Θ` of this fixed point (`exists_periodic_of_fix`) equals
  `ũ` on `Ω̄ × [0, 1]`;
* `T1Data.instab`: if `λ(d₂, c) < λ(d₁, c)`, then `E₁ = (ũ, 0)` is linearly unstable:
  `λ(d₂, m − ũ) = λ(d₂, c) − λ(d₁, c) < 0` (book p. 52; shift of the potential by a constant), with
  a positive eigenfunction in the form used by `NeuSys.gas_of_e3`;
* `T1Data.exists_lt`: `λ(d₂, c) < λ(d₁, c)` for some `d₂ ∈ (d₁, d₁ + ε)`, every `ε > 0`
  (`∂_d λ(d₁, c) < 0`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.semi`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.instab`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.T1Data.exists_lt`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2 ReactionDiffusionLib.LamLou.Internal.Ch02Sys
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

namespace T1Data

variable {Ω : Set E} (D : T1Data Ω) {hN : 0 < N} {d : Fin 2 → ℝ} {σ : Fin 2 → ℝ}

/-- The pair `(ũ, 0)`. -/
@[expose] def uPair : Fin 2 → E × ℝ → ℝ := ![fun X => D.η * D.φ X, fun _ => 0]

/-- **`(ũ, 0)` solves the competition system on `[0, 1]`.** -/
theorem sol_u (hΩ : IsOpen Ω) (P : NeuSys hN Ω d) (hd0 : d 0 = D.d₁) (hσ0 : σ 0 = 1) :
    P.Sol σ D.m 0 1 D.uPair := by
  intro k
  fin_cases k
  · have h := isSrcSol_of_periodicStrong (D.isPeriodicStrong_u hΩ)
    rw [← hd0] at h
    have h2 := isSrcSol_congr_bdry h (p' := ptOf (P.β 0)) (p0' := p0Of (P.γ 0)) fun X hX =>
      ⟨(P.heq 0 X ⟨hX.1, mem_univ _⟩).1.symm, (P.heq 0 X ⟨hX.1, mem_univ _⟩).2.symm⟩
    refine h2.congr_src fun X _ => ?_
    simp only [uPair, compSrc, hσ0, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    ring
  · refine IsSrcSol.zero.congr_src fun X _ => ?_
    change (0 : ℝ) = σ 1 * 0 * _
    ring

theorem uPair_bound (hΩb : Bornology.IsBounded Ω) :
    ∃ B, ∀ i, ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 ≤ D.uPair i X ∧ D.uPair i X ≤ B := by
  obtain ⟨B, hB0, hB⟩ := exists_abs_le_of_periodic (m := fun X => D.η * D.φ X) hΩb
    (continuousOn_const.mul D.hφc) (fun x t => by simp only [D.hφper])
  refine ⟨B, fun i X hX => ?_⟩
  have hXu : X ∈ closure Ω ×ˢ (univ : Set ℝ) := ⟨hX.1, mem_univ _⟩
  fin_cases i
  · have h1 := (abs_le.1 (hB X hXu)).2
    have h2 := mul_pos D.hη (D.hφpos X hXu)
    exact ⟨h2.le, h1⟩
  · exact ⟨le_rfl, hB0⟩

/-- The datum `ũ(·, 0)`. -/
@[expose] def u₀ : C(closure Ω, ℝ) :=
  ⟨fun y => D.η * D.φ ((y : E), 0), continuous_const.mul
    (D.hφc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun y => ⟨y.2, mem_univ _⟩)⟩

/-- **`(ũ(·, 0), 0)` is a fixed point of the period map.** -/
theorem fix_u (hΩ : IsOpen Ω) (P : NeuSys hN Ω d) (hd0 : d 0 = D.d₁) (hσ0 : σ 0 = 1)
    (hc : CompCoef Ω σ D.m) :
    (![D.u₀, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧ P.pmap σ D.m ![D.u₀, 0] = ![D.u₀, 0] := by
  have hs := D.isPeriodicStrong_u hΩ
  rw [← hd0] at hs
  have hL : D.u₀ ∈ P.L 0 := mem_liftSet_of_strong (P.set 0 one_pos)
    (fun X hX => ⟨(P.heq 0 X ⟨hX.1, mem_univ _⟩).1, (P.heq 0 X ⟨hX.1, mem_univ _⟩).2⟩) hs
    (fun y => rfl)
  have hxD : (![D.u₀, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
    refine P.mem_D.2 fun i => ?_
    fin_cases i
    · exact ⟨hL, fun y => (mul_pos D.hη (D.hφpos _ ⟨y.2, mem_univ _⟩)).le⟩
    · exact ⟨(P.L 1).zero_mem, fun _ => le_rfl⟩
  refine ⟨hxD, ?_⟩
  obtain ⟨B, hB⟩ := D.uPair_bound P.isBounded
  have h := P.pmap_eq hc hxD le_rfl (D.sol_u hΩ P hd0 hσ0) (fun i y => by
    fin_cases i
    · rfl
    · rfl) hB
  funext i
  ext y
  rw [h i y]
  fin_cases i
  · change D.η * D.φ ((y : E), 1) = D.η * D.φ ((y : E), 0)
    have e := D.hφper (y : E) 0
    rw [zero_add] at e
    rw [e]
  · rfl

/-- **The semi-trivial periodic state `E₁ = (ũ, 0)`** as a fixed point of the period map, with
its periodic strong representative `Θ = ũ` on `Ω̄ × [0, 1]`. -/
theorem semi (hΩ : IsSmoothConnectedDomain Ω) (P : NeuSys hN Ω d) (hd0 : d 0 = D.d₁)
    (hσ0 : σ 0 = 1) (hc : CompCoef Ω σ D.m) :
    (![D.u₀, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧ P.pmap σ D.m ![D.u₀, 0] = ![D.u₀, 0] ∧
      D.u₀ ≠ 0 ∧ ∃ Θ : E × ℝ → ℝ,
        (∀ (T' : ℝ) (u : Fin 2 → E × ℝ → ℝ) (B : ℝ), 1 ≤ T' → P.Sol σ D.m 0 T' u →
          (∀ i (y : closure Ω), u i (y, 0) = (![D.u₀, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
          (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
          ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X) ∧
        ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = D.η * D.φ X := by
  obtain ⟨hxD, hfix⟩ := D.fix_u hΩ.isOpen P hd0 hσ0 hc
  have hd : 0 < d 0 := hd0 ▸ D.hd₁
  obtain ⟨Θ, -, -, -, -, hΘu, -⟩ := P.exists_periodic_of_fix hΩ hd hc hxD hfix
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  refine ⟨hxD, hfix, fun h => ?_, Θ, hΘu, fun X hX => ?_⟩
  · have h1 : D.u₀ ⟨x₀, subset_closure hx₀⟩ = 0 := by rw [h]; rfl
    have h2 := mul_pos D.hη (D.hφpos ((x₀ : E), 0) ⟨subset_closure hx₀, mem_univ _⟩)
    change D.η * D.φ ((x₀ : E), 0) = 0 at h1
    linarith
  · obtain ⟨B, hB⟩ := D.uPair_bound P.isBounded
    exact hΘu 1 D.uPair B le_rfl (D.sol_u hΩ.isOpen P hd0 hσ0) (fun i y => by
      fin_cases i
      · rfl
      · rfl) hB X hX

/-- **Instability of `E₁`** (book p. 52): `λ(d₂, m − ũ) = λ(d₂, c) − λ(d₁, c) < 0`. -/
theorem instab (hΩ : IsOpen Ω) {d₂ : ℝ} (hd₂ : 0 < d₂) (hlt : D.lam d₂ < D.lam D.d₁)
    (hσ1 : σ 1 = 1) {Θ : E × ℝ → ℝ} (hΘ : ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = D.η * D.φ X) :
    ∃ μ : ℝ, μ < 0 ∧ ∃ ψ : E × ℝ → ℝ,
      IsPeriodicParabolicStrongSolution Ω 1 (constA N d₂) 0 (fun X => σ 1 * (D.m X - Θ X))
        (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X) ∧
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X := by
  obtain ⟨ψ, hψ, hψpos, -⟩ := isTauEig_one_iff.1 (D.hlam d₂ hd₂)
  have h1 := isPeriodicStrong_add_const (k := D.lam D.d₁) (c' := fun X => D.c X + D.lam D.d₁)
    (f' := fun X => (D.lam d₂ - D.lam D.d₁) * ψ X) hψ (fun _ => rfl) (fun _ => by ring)
  refine ⟨D.lam d₂ - D.lam D.d₁, by linarith, ψ,
    Ch02Thm232.isPeriodicStrong_congr_c (fun X hX => ?_) h1 hΩ, hψpos⟩
  rw [hσ1, one_mul, hΘ X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩, D.m_sub]

/-- **`λ(d₂, c) < λ(d₁, c)` for `d₂` slightly larger than `d₁`** (`∂_d λ(d₁, c) < 0`). -/
theorem exists_lt {ε : ℝ} (hε : 0 < ε) :
    ∃ d₂ : ℝ, D.d₁ < d₂ ∧ d₂ < D.d₁ + ε ∧ D.lam d₂ < D.lam D.d₁ := by
  obtain ⟨Dv, hDv, hder⟩ := D.hderiv
  have ht : Tendsto (slope D.lam D.d₁) (𝓝[>] D.d₁) (𝓝 Dv) :=
    (hasDerivAt_iff_tendsto_slope.1 hder).mono_left
      (nhdsWithin_mono D.d₁ fun x hx => Set.mem_compl_singleton_iff.2 (ne_of_gt hx))
  obtain ⟨d₂, hneg, hmem⟩ := ((ht.eventually (gt_mem_nhds hDv)).and
    (Ioo_mem_nhdsGT (by linarith : D.d₁ < D.d₁ + ε))).exists
  refine ⟨d₂, hmem.1, hmem.2, ?_⟩
  rw [slope_def_field] at hneg
  have hpos : 0 < d₂ - D.d₁ := by linarith [hmem.1]
  have := (div_neg_iff.1 hneg)
  rcases this with ⟨-, h⟩ | ⟨h, -⟩
  · linarith
  · linarith

end T1Data

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
