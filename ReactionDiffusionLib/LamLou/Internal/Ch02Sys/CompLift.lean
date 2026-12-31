/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompExist
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcKrylov
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ConstSetting
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.Compare

/-!
# The competition system with liftable data (internal)

Lam–Lou §2.3, system (2.35), instance for liftable data. Each species `i` has
its own `EvolSetting` (zero-order coefficient `0`); the scalar zero-initial solver is
`EvolSetting.src_solution` (`EvolSetting.exists_zero_srcSol`) and a liftable initial value
`u₀ ∈ liftSet Ω β γ q T` is the trace of a homogeneous solution (`EvolSetting.exists_hom_srcSol`,
from `lift_solution`). The two settings share the constants of `EvolHyp` after weakening
(`EvolHyp.weaken`, `EvolHyp.zero_bound`). `exists_isCompSol_of_lift`: nonnegative liftable data
bounded by `R ≥ max m` give a solution on `[0, T]` with `0 ≤ u ≤ R`.

`exists_neumann_compSol`: for the Neumann problem with constant diffusions `d_i > 0` (system
(2.35) divided by `τ`: `a_0 = d_0 I`, `a_1 = d_1 I`) there are `1`-periodic boundary coefficients
`β_i, γ_i` (equal to the Neumann data on `∂Ω × ℝ`) such that for all `q > N + 2`, `T > 0` the
above holds with data in `liftSet Ω (β i) (γ i) q T`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.exists_isCompSol_of_lift`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.exists_neumann_compSol`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped NNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- `EvolHyp` with zero-order coefficient `0` holds with the bound `k = 0`. -/
theorem EvolHyp.zero_bound {lam Λ k : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hH : EvolHyp Ω lam Λ k a b p (fun _ => 0) p0) :
    EvolHyp Ω lam Λ 0 a b p (fun _ => 0) p0 :=
  ⟨hH.hN, hH.hΩ, hH.hlam, hH.hco, le_rfl, fun _ _ => le_rfl, hH.hobl⟩

variable {hN : 0 < N} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- The zero-initial solver of an `EvolSetting`. -/
theorem EvolSetting.exists_zero_srcSol
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 T)) :
    ∃ z, IsSrcSol Ω a b p c p0 0 T F z ∧ ∀ x ∈ closure Ω, z (x, 0) = 0 := by
  obtain ⟨-, -, -, -, U, -, -, -, -, hsol, hU0, -⟩ := Ch03Per.EvolSetting.src_solution S hF
  exact ⟨fun X => (U X).re, hsol, fun x hx => by simp [hU0 x hx]⟩

/-- A liftable initial value is the trace of a homogeneous solution. -/
theorem EvolSetting.exists_hom_srcSol
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    {u₀ : C(closure Ω, ℝ)} (hu₀ : u₀ ∈ liftSet Ω β γ q T) :
    ∃ h, IsSrcSol Ω a b p c p0 0 T (fun _ => 0) h ∧ ∀ x : closure Ω, h (x, 0) = u₀ x := by
  obtain ⟨-, -, -, -, -, U, -, -, -, -, -, -, hsol, hU0, -⟩ := S.lift_solution hu₀
  exact ⟨fun X => (U X).re, Ch03Per.IsEvolSol.isSrcSol hsol, hU0⟩

/-- **Existence for liftable data.** See the module docstring. -/
theorem exists_isCompSol_of_lift {α : Fin 2 → ℝ≥0} {κ K δ θ lam Λ k : Fin 2 → ℝ}
    {aK : Fin 2 → ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : Fin 2 → ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : Fin 2 → ℝ × (Fin N → ℝ) → ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (S : ∀ i, EvolSetting hN Ω (α i) (κ i) (K i) (δ i) (θ i) (aK i) (bK i) (cK i) (β i) (γ i) q T
      (lam i) (Λ i) (k i) (a i) (b i) (p i) (fun _ => 0) (p0 i))
    {σ : Fin 2 → ℝ} (hσ : ∀ i, 0 ≤ σ i) {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (hm : ContinuousOn m (closure Ω ×ˢ Icc 0 T))
    (hmR : ∀ X ∈ closure Ω ×ˢ Icc 0 T, m X ≤ R)
    {u₀ : Fin 2 → C(closure Ω, ℝ)} (hu₀ : ∀ i, u₀ i ∈ liftSet Ω (β i) (γ i) q T)
    (h0 : ∀ i, ∀ x : closure Ω, 0 ≤ u₀ i x ∧ u₀ i x ≤ R) :
    ∃ u, IsCompSol Ω a b p p0 σ m 0 T u ∧ (∀ i, ∀ x : closure Ω, u i (x, 0) = u₀ i x) ∧
      ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R := by
  have hT := (S 0).hT
  set lc : ℝ := min (lam 0) (lam 1) with hlc
  set Λc : ℝ := max (Λ 0) (Λ 1) with hΛc
  have hlc0 : 0 < lc := lt_min (S 0).evol.hlam (S 1).evol.hlam
  have hH : ∀ i, EvolHyp Ω lc Λc 0 (a i) (b i) (p i) (fun _ => 0) (p0 i) := by
    intro i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · exact EvolHyp.weaken (EvolHyp.zero_bound (S 0).evol) hlc0 (min_le_left _ _)
        (le_max_left _ _)
    · exact EvolHyp.weaken (EvolHyp.zero_bound (S 1).evol) hlc0 (min_le_right _ _)
        (le_max_right _ _)
  choose h hh hh0 using fun i => EvolSetting.exists_hom_srcSol (S i) (hu₀ i)
  obtain ⟨u, hu, hu0, hb⟩ := exists_isCompSol hT.le hR hσ hH hm hmR
    (fun i F hF => EvolSetting.exists_zero_srcSol (S i) F hF) hh
    (fun i x hx => by rw [hh0 i ⟨x, hx⟩]; exact h0 i ⟨x, hx⟩)
  exact ⟨u, hu, fun i x => by rw [hu0 i x x.2, hh0 i x], hb⟩

/-- **The Neumann competition system with liftable data.** See the module docstring. -/
theorem exists_neumann_compSol (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {d : Fin 2 → ℝ} (hd : ∀ i, 0 < d i) :
    ∃ (β : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : Fin 2 → ℝ × (Fin N → ℝ) → ℝ),
      (∀ i j (s : ℝ) (y : Fin N → ℝ), β i j (s + 1, y) = β i j (s, y)) ∧
      (∀ i (s : ℝ) (y : Fin N → ℝ), γ i (s + 1, y) = γ i (s, y)) ∧
      (∀ i, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
        ptOf (β i) X = -inwardUnitNormal Ω X.1 ∧ p0Of (γ i) X = 0) ∧
      ∀ q T : ℝ, (N : ℝ) + 2 < q → 0 < T →
        ∀ (σ : Fin 2 → ℝ), (∀ i, 0 ≤ σ i) → ∀ (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (R : ℝ),
        0 ≤ R → ContinuousOn m (closure Ω ×ˢ Icc 0 T) → (∀ X ∈ closure Ω ×ˢ Icc 0 T, m X ≤ R) →
        ∀ u₀ : Fin 2 → C(closure Ω, ℝ), (∀ i, u₀ i ∈ liftSet Ω (β i) (γ i) q T) →
        (∀ i, ∀ x : closure Ω, 0 ≤ u₀ i x ∧ u₀ i x ≤ R) →
        ∃ u, IsCompSol Ω (fun i => constA N (d i)) (fun _ => 0) (fun i => ptOf (β i))
            (fun i => p0Of (γ i)) σ m 0 T u ∧
          (∀ i, ∀ x : closure Ω, u i (x, 0) = u₀ i x) ∧
          ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R := by
  have hc : (fun _ : EuclideanSpace ℝ (Fin N) × ℝ => -(0 : ℝ)) = fun _ => 0 := by
    funext; simp
  choose κ K δ θ lam Λ k β γ hβ hγ heq hS using fun i => exists_evolSetting_const hN hΩ (hd i) 0
  refine ⟨β, γ, hβ, hγ, heq, fun q T hq hT σ hσ m R hR hm hmR u₀ hu₀ h0 => ?_⟩
  have S : ∀ i, EvolSetting hN Ω 1 (κ i) (K i) (δ i) (θ i) (aKOf (constA N (d i))) (bKOf 0)
      (cKOf fun _ => -0) (β i) (γ i) q T (lam i) (Λ i) (k i) (constA N (d i)) 0 (ptOf (β i))
      (fun _ => 0) (p0Of (γ i)) := fun i => by
    have := hS i q T hq hT
    rw [hc] at this ⊢
    exact this
  exact exists_isCompSol_of_lift (α := fun _ => 1) (aK := fun i => aKOf (constA N (d i)))
    (bK := fun _ => bKOf 0) (cK := fun _ => cKOf fun _ => -0) S hσ hR hm hmR hu₀ h0

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
