/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompLift
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompCompare
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.Compare
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.TopExt

/-!
# The Neumann competition system: standing data (internal)

Lam–Lou §2.3, system (2.35) divided by `τ`. `NeuSys hN Ω d` bundles, for the
constant diffusions `d 0, d 1 > 0`, the Krylov-side data of `exists_evolSetting_const`: the
`1`-periodic boundary coefficients `β i, γ i` (equal to the Neumann data on `∂Ω × ℝ`) and the
constants of an `EvolSetting` valid for every exponent `q > N + 2` and every length `T > 0`
(`exists_neuSys`). With the fixed exponent `expQ N = N + 3`:

* `NeuSys.Sol P σ m s t u`: `u` solves the competition system on `[s, t]` (source class);
* `NeuSys.L P i = liftSet Ω (β i) (γ i) (N + 3) 1`: liftable data of species `i`;
* `NeuSys.D P`: pairs of nonnegative liftable data;
* `NeuSys.hyp`: the common `EvolHyp` of both species (zero-order coefficient `0`);
* `NeuSys.exists_sol`: data in `D` bounded by `R ≥ max m` give a solution on `[0, T]`, `T ≥ 1`,
  with `0 ≤ u ≤ R`.

`exists_abs_le_of_periodic`: a continuous `1`-periodic `m` on `Ω̄ × ℝ` is bounded.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.exists_neuSys`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_sol`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open Set Filter TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ}

/-- The fixed integrability exponent `N + 3 > N + 2`. -/
def expQ (N : ℕ) : ℝ := (N : ℝ) + 3

theorem lt_expQ (N : ℕ) : (N : ℝ) + 2 < expQ N := by unfold expQ; linarith

/-- **Standing data of the Neumann competition system** with constant diffusions `d i`. -/
structure NeuSys (hN : 0 < N) (Ω : Set (EuclideanSpace ℝ (Fin N))) (d : Fin 2 → ℝ) where
  /-- Krylov constant. -/
  κ : Fin 2 → ℝ
  /-- Krylov constant. -/
  K : Fin 2 → ℝ
  /-- Krylov constant. -/
  δ : Fin 2 → ℝ
  /-- Krylov constant. -/
  θ : Fin 2 → ℝ
  /-- Ellipticity constant. -/
  lam : Fin 2 → ℝ
  /-- Coefficient bound. -/
  Λ : Fin 2 → ℝ
  /-- Bound of the zero-order coefficient. -/
  k : Fin 2 → ℝ
  /-- Time-first oblique vector. -/
  β : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ
  /-- Time-first Robin coefficient. -/
  γ : Fin 2 → ℝ × (Fin N → ℝ) → ℝ
  hβ : ∀ i j (s : ℝ) (y : Fin N → ℝ), β i j (s + 1, y) = β i j (s, y)
  hγ : ∀ i (s : ℝ) (y : Fin N → ℝ), γ i (s + 1, y) = γ i (s, y)
  heq : ∀ i, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
    ptOf (β i) X = -inwardUnitNormal Ω X.1 ∧ p0Of (γ i) X = 0
  setting : ∀ i (q T : ℝ), (N : ℝ) + 2 < q → 0 < T →
    EvolSetting hN Ω 1 (κ i) (K i) (δ i) (θ i) (aKOf (constA N (d i))) (bKOf 0)
      (cKOf fun _ => 0) (β i) (γ i) q T (lam i) (Λ i) (k i) (constA N (d i)) 0 (ptOf (β i))
      (fun _ => 0) (p0Of (γ i))

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ}

/-- **Existence of the standing data** (from `exists_evolSetting_const`). -/
theorem exists_neuSys (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) (hd : ∀ i, 0 < d i) :
    Nonempty (NeuSys hN Ω d) := by
  have hc : (fun _ : EuclideanSpace ℝ (Fin N) × ℝ => -(0 : ℝ)) = fun _ => 0 := by
    funext; simp
  choose κ K δ θ lam Λ k β γ hβ hγ heq hS using fun i => exists_evolSetting_const hN hΩ (hd i) 0
  exact ⟨⟨κ, K, δ, θ, lam, Λ, k, β, γ, hβ, hγ, heq, fun i q T hq hT => by
    have h := hS i q T hq hT
    rw [hc] at h
    exact h⟩⟩

namespace NeuSys

variable {hN : 0 < N} (P : NeuSys hN Ω d)

/-- Solutions of the competition system (2.35) (divided by `τ`) on `[s, t]`. -/
abbrev Sol (σ : Fin 2 → ℝ) (m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (s t : ℝ)
    (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop :=
  IsCompSol Ω (fun i => constA N (d i)) (fun _ => 0) (fun i => ptOf (P.β i))
    (fun i => p0Of (P.γ i)) σ m s t u

/-- Liftable data of species `i` (exponent `N + 3`, length `1`). -/
def L (i : Fin 2) : Submodule ℝ C(closure Ω, ℝ) := liftSet Ω (P.β i) (P.γ i) (expQ N) 1

/-- Pairs of nonnegative liftable data. -/
def D : Set (Fin 2 → C(closure Ω, ℝ)) := {x | ∀ i, x i ∈ P.L i ∧ ∀ y, 0 ≤ x i y}

/-- The common ellipticity constant. -/
def lc : ℝ := min (P.lam 0) (P.lam 1)

/-- The common coefficient bound. -/
def Λc : ℝ := max (P.Λ 0) (P.Λ 1)

/-- The `EvolSetting` of species `i` with exponent `N + 3` on `(0, T)`. -/
theorem set (i : Fin 2) {T : ℝ} (hT : 0 < T) :
    EvolSetting hN Ω 1 (P.κ i) (P.K i) (P.δ i) (P.θ i) (aKOf (constA N (d i))) (bKOf 0)
      (cKOf fun _ => 0) (P.β i) (P.γ i) (expQ N) T (P.lam i) (P.Λ i) (P.k i) (constA N (d i)) 0
      (ptOf (P.β i)) (fun _ => 0) (p0Of (P.γ i)) :=
  P.setting i _ T (lt_expQ N) hT

/-- **The common `EvolHyp`** of both species. -/
theorem hyp (i : Fin 2) :
    EvolHyp Ω P.lc P.Λc 0 (constA N (d i)) 0 (ptOf (P.β i)) (fun _ => 0) (p0Of (P.γ i)) := by
  have hlc0 : 0 < P.lc := lt_min (P.set 0 one_pos).evol.hlam (P.set 1 one_pos).evol.hlam
  obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  · exact EvolHyp.weaken (EvolHyp.zero_bound (P.set 0 one_pos).evol) hlc0 (min_le_left _ _)
      (le_max_left _ _)
  · exact EvolHyp.weaken (EvolHyp.zero_bound (P.set 1 one_pos).evol) hlc0 (min_le_right _ _)
      (le_max_right _ _)

include P in
theorem isOpen : IsOpen Ω := (P.set 0 one_pos).hΩ

include P in
theorem isBounded : Bornology.IsBounded Ω := (P.set 0 one_pos).hΩb

include P in
theorem isCompact_closure : IsCompact (closure Ω) := P.isBounded.isCompact_closure

include P in
theorem compactSpace : CompactSpace (closure Ω) :=
  isCompact_iff_compactSpace.1 P.isCompact_closure

/-- Liftable data with length `1` are liftable with length `T ≥ 1`. -/
theorem L_le {T : ℝ} (hT : 1 ≤ T) (i : Fin 2) :
    P.L i ≤ liftSet Ω (P.β i) (P.γ i) (expQ N) T :=
  liftSet_mono P.isOpen one_pos hT

/-- **Existence for data in `D`.** -/
theorem exists_sol {T : ℝ} (hT : 1 ≤ T) {σ : Fin 2 → ℝ} (hσ : ∀ i, 0 ≤ σ i)
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {R : ℝ} (hR : 0 ≤ R)
    (hm : ContinuousOn m (closure Ω ×ˢ Icc 0 T)) (hmR : ∀ X ∈ closure Ω ×ˢ Icc 0 T, m X ≤ R)
    {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) (hxR : ∀ i y, x i y ≤ R) :
    ∃ u, P.Sol σ m 0 T u ∧ (∀ i (y : closure Ω), u i (y, 0) = x i y) ∧
      ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R := by
  have hT0 : 0 < T := by linarith
  exact exists_isCompSol_of_lift (α := fun _ => 1) (aK := fun i => aKOf (constA N (d i)))
    (bK := fun _ => bKOf 0) (cK := fun _ => cKOf fun _ => 0) (fun i => P.set i hT0) hσ hR hm
    hmR (fun i => P.L_le hT i (hx i).1) fun i y => ⟨(hx i).2 y, hxR i y⟩

end NeuSys

/-- **A continuous `1`-periodic function on `Ω̄ × ℝ` is bounded** (`Ω` bounded). -/
theorem exists_abs_le_of_periodic (hΩb : Bornology.IsBounded Ω)
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hm : ContinuousOn m (closure Ω ×ˢ univ))
    (hper : ∀ x t, m (x, t + 1) = m (x, t)) :
    ∃ B, 0 ≤ B ∧ ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ B := by
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn
    (hm.mono (prod_mono subset_rfl (subset_univ _)))
  refine ⟨max C 0, le_max_right _ _, fun X hX => ?_⟩
  have hp : Function.Periodic (fun t => m (X.1, t)) 1 := fun t => hper X.1 t
  obtain ⟨t', ht', heq⟩ := hp.exists_mem_Ico₀ one_pos X.2
  have h1 := hC (X.1, t') ⟨hX.1, Ico_subset_Icc_self ht'⟩
  rw [Real.norm_eq_abs] at h1
  have e : m X = m (X.1, t') := heq
  rw [e]
  exact h1.trans (le_max_left _ _)

/-- Integer time shifts of a `1`-periodic function. -/
theorem periodic_nat {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hper : ∀ x t, m (x, t + 1) = m (x, t)) (n : ℕ) (X : EuclideanSpace ℝ (Fin N) × ℝ) :
    m (X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ))) = m X := by
  have hp : Function.Periodic (fun t => m (X.1, t)) 1 := fun t => hper X.1 t
  have h := hp.nat_mul n X.2
  simp only [mul_one] at h
  have e : X + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)) = (X.1, X.2 + n) := by
    ext <;> simp
  rw [e, h]

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
