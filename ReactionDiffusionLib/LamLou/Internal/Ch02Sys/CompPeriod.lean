/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompLift
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysShift
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.ShiftStrong

/-!
# The time-`T` values of the competition system are liftable (internal)

Lam–Lou §2.3, system (2.35), first part. `mem_liftSet_at`: let `w` be a
source solution on `[0, 2T]` (zero-order coefficient `0`, continuous source `F`) whose initial
value `u₀` is liftable, with `T`-periodic boundary coefficients `β, γ`. Then `w(·, T)` is
liftable. Proof: `w = h + z` with `h` the homogeneous solution from `u₀`
(`EvolSetting.exists_hom_srcSol`) and `z` the zero-initial source solution; `h(·, T) =
liftOp u₀ ∈ liftSet` (`Ch02Evol.liftOp_mem`), `z(·, T) ∈ liftSet` (`Ch03Per.src_mem_liftSet`).

Consequently the period map of (2.35) sends nonnegative liftable data into liftable data
(`IsCompSol.mem_liftSet_at`), so the semiflow at the times `T, 2T, …` never leaves `liftSet`.
Time translation of solutions (`IsCompSol.shift`) handles the restart at time `T` when `m` and
the coefficients are `T`-periodic.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.mem_liftSet_at`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.mem_liftSet_at`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.shift`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The time-`T` value of a source solution with liftable data is liftable.** See the module
docstring. -/
theorem mem_liftSet_at
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p (fun _ => 0) p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * T) lam Λ k a b p (fun _ => 0) p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y))
    {u₀ : C(closure Ω, ℝ)} (hu₀ : u₀ ∈ liftSet Ω β γ q T)
    {F w : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 (2 * T)))
    (hw : IsSrcSol Ω a b p (fun _ => 0) p0 0 (2 * T) F w)
    (hw0 : ∀ x : closure Ω, w (x, 0) = u₀ x) :
    ∃ v ∈ liftSet Ω β γ q T, ∀ x : closure Ω, v x = w (x, T) := by
  have hT := S.hT
  have hu₂ : u₀ ∈ liftSet Ω β γ q (2 * T) := liftSet_mono S.hΩ hT (by linarith) hu₀
  obtain ⟨h, hh, hh0⟩ := EvolSetting.exists_hom_srcSol S₂ hu₂
  have hz : IsSrcSol Ω a b p (fun _ => 0) p0 0 (2 * T) F (fun X => w X - h X) :=
    (hw.sub hh).congr_src fun X _ => sub_zero _
  have hz0 : ∀ x ∈ closure Ω, w (x, 0) - h (x, 0) = 0 := fun x hx => by
    rw [hw0 ⟨x, hx⟩, hh0 ⟨x, hx⟩, sub_self]
  obtain ⟨w', hw', hw'eq⟩ := src_mem_liftSet S S₂ hβper hγper hF hz hz0
  have hlo := liftOp_mem S S₂ hβper hγper ⟨u₀, hu₀⟩
  have happ : ∀ x : closure Ω, liftOp S ⟨u₀, hu₀⟩ x = h (x, T) :=
    liftOp_apply S ⟨u₀, hu₀⟩ (hh.mono_right (by linarith)).isEvolSol fun x => hh0 x
  refine ⟨liftOp S ⟨u₀, hu₀⟩ + w', add_mem hlo hw', fun x => ?_⟩
  rw [ContinuousMap.add_apply, happ x, hw'eq x]
  ring

/-- **The period map of the competition system preserves liftable data.** For a solution on
`[0, 2T]` with liftable data and `m` continuous on `Ω̄ × [0, 2T]`, the values at time `T` are
liftable. -/
theorem IsCompSol.mem_liftSet_at {α : Fin 2 → ℝ≥0} {κ K δ θ lam Λ k : Fin 2 → ℝ}
    {aK : Fin 2 → ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : Fin 2 → ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin 2 → Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : Fin 2 → ℝ × (Fin N → ℝ) → ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (S : ∀ i, EvolSetting hN Ω (α i) (κ i) (K i) (δ i) (θ i) (aK i) (bK i) (cK i) (β i) (γ i) q T
      (lam i) (Λ i) (k i) (a i) (b i) (p i) (fun _ => 0) (p0 i))
    (S₂ : ∀ i, EvolSetting hN Ω (α i) (κ i) (K i) (δ i) (θ i) (aK i) (bK i) (cK i) (β i) (γ i) q
      (2 * T) (lam i) (Λ i) (k i) (a i) (b i) (p i) (fun _ => 0) (p0 i))
    (hβper : ∀ i j (s : ℝ) (y : Fin N → ℝ), β i j (s + T, y) = β i j (s, y))
    (hγper : ∀ i (s : ℝ) (y : Fin N → ℝ), γ i (s + T, y) = γ i (s, y))
    {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hm : ContinuousOn m (closure Ω ×ˢ Icc 0 (2 * T)))
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsCompSol Ω a b p p0 σ m 0 (2 * T) u)
    {u₀ : Fin 2 → C(closure Ω, ℝ)} (hu₀ : ∀ i, u₀ i ∈ liftSet Ω (β i) (γ i) q T)
    (hu0 : ∀ i, ∀ x : closure Ω, u i (x, 0) = u₀ i x) :
    ∀ i, ∃ v ∈ liftSet Ω (β i) (γ i) q T, ∀ x : closure Ω, v x = u i (x, T) := by
  intro i
  have hF : ContinuousOn (fun X => compSrc σ m i X (fun l => u l X))
      (closure Ω ×ˢ Icc 0 (2 * T)) :=
    (continuousOn_const.mul (hu i).cont).mul ((hm.sub (hu 0).cont).sub (hu 1).cont)
  exact Ch02Sys.mem_liftSet_at (S i) (S₂ i) (hβper i) (hγper i) (hu₀ i) hF (hu i) (hu0 i)

/-- **Time translation of solutions of the competition system** (coefficients invariant under
the time shift `τ`; the shifted solution solves the system with `m(·, · + τ)`). -/
theorem IsCompSol.shift {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {τ T' : ℝ}
    (hco : ∀ i, ∀ X ∈ Ω ×ˢ (univ : Set ℝ),
      a i (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = a i X ∧
      b i (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = b i X)
    (hpb : ∀ i, ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      p i (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = p i X ∧
      p0 i (X + ((0 : EuclideanSpace ℝ (Fin N)), τ)) = p0 i X)
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsCompSol Ω a b p p0 σ m τ (τ + T') u) :
    IsCompSol Ω a b p p0 σ (fun X => m (X + ((0 : EuclideanSpace ℝ (Fin N)), τ))) 0 T'
      (fun i X => u i (X + ((0 : EuclideanSpace ℝ (Fin N)), τ))) := fun i =>
  IsSrcSol.shift (fun X hX => ⟨(hco i X hX).1, (hco i X hX).2, rfl⟩) (hpb i) (hu i)

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
