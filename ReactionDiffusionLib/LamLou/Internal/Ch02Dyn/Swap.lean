/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogAttract

/-!
# Exchange of the two species (internal)

Preparation (Lam–Lou §2.3, system (2.35) divided by `τ`). The competition system
is symmetric under the exchange of the species. `sw x i = x (Fin.rev i)`;
`NeuSys.swap P : NeuSys hN Ω (sw d)` carries the standing data of `P` with the species exchanged,
so that `P.swap.L i = P.L (Fin.rev i)` definitionally.

* `NeuSys.sol_swap`, `NeuSys.pmap_swap`, `NeuSys.iter_swap`: solutions, the period map and its
  iterates commute with the exchange;
* the axis `x_0 = 0` (the logistic equation of the second species): `pmap_fst_eq_zero`,
  `iter_fst`, `exists_upper_fix_snd`, `fix_le_upper_snd`, `fix_unique_snd`, transported from the
  axis `x_1 = 0` (`LogUpper`, `LogUnique`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.swap`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.pmap_swap`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.fix_unique_snd`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

open Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- Exchange of the two species. -/
abbrev sw {α : Type*} (x : Fin 2 → α) : Fin 2 → α := fun i => x (Fin.rev i)

theorem rev_zero_two : Fin.rev (0 : Fin 2) = 1 := rfl

theorem rev_one_two : Fin.rev (1 : Fin 2) = 0 := rfl

@[simp] theorem sw_zero {α : Type*} (x : Fin 2 → α) : sw x 0 = x 1 := rfl

@[simp] theorem sw_one {α : Type*} (x : Fin 2 → α) : sw x 1 = x 0 := rfl

theorem sw_sw {α : Type*} (x : Fin 2 → α) : sw (sw x) = x := by
  funext _; simp [sw, Fin.rev_rev]

theorem sw_vec {α : Type*} (a b : α) : sw ![a, b] = ![b, a] := by
  funext i; fin_cases i <;> rfl

theorem continuous_sw {X : Type*} [TopologicalSpace X] : Continuous (sw : (Fin 2 → X) → _) :=
  continuous_pi fun _ => continuous_apply _

theorem tendsto_sw_iff {X : Type*} [TopologicalSpace X] {f : ℕ → Fin 2 → X} {g : Fin 2 → X} :
    Tendsto (fun n => sw (f n)) atTop (𝓝 (sw g)) ↔ Tendsto f atTop (𝓝 g) := by
  refine ⟨fun h => ?_, fun h => (continuous_sw.tendsto g).comp h⟩
  have := (continuous_sw.tendsto (sw g)).comp h
  simpa [Function.comp_def, sw_sw] using this

end ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Dyn

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- The coefficient hypotheses are symmetric. -/
theorem CompCoef.swap {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hc : CompCoef Ω σ m) : CompCoef Ω (sw σ) m :=
  ⟨fun _ => hc.hσ _, hc.cont, hc.per⟩

namespace NeuSys

/-- **The standing data with the species exchanged.** -/
def swap (P : NeuSys hN Ω d) : NeuSys hN Ω (sw d) where
  κ := sw P.κ
  K := sw P.K
  δ := sw P.δ
  θ := sw P.θ
  lam := sw P.lam
  Λ := sw P.Λ
  k := sw P.k
  β := sw P.β
  γ := sw P.γ
  hβ i := P.hβ (Fin.rev i)
  hγ i := P.hγ (Fin.rev i)
  heq i := P.heq (Fin.rev i)
  setting i := P.setting (Fin.rev i)

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

theorem swap_L (i : Fin 2) : P.swap.L i = P.L (Fin.rev i) := rfl

theorem mem_swap_D {x : Fin 2 → C(closure Ω, ℝ)} : sw x ∈ P.swap.D ↔ x ∈ P.D := by
  constructor
  · intro h i
    have h' := h (Fin.rev i)
    simp only [sw, swap_L, Fin.rev_rev] at h'
    exact h'
  · intro h i
    exact h (Fin.rev i)

/-- **Solutions with the species exchanged.** -/
theorem sol_swap {s t : ℝ} {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : P.Sol σ m s t u) : P.swap.Sol (sw σ) m s t (sw u) := by
  intro k
  refine (hu (Fin.rev k)).congr_src fun X _ => ?_
  obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
  all_goals simp only [compSrc, sw, rev_zero_two, rev_one_two]; ring

/-- **The period map commutes with the exchange.** -/
theorem pmap_swap (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) :
    P.swap.pmap (sw σ) m (sw x) = sw (P.pmap σ m x) := by
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR0 hmR hx
    (fun i y => (le_abs_self _).trans (hxR i y))
  have he := P.swap.pmap_eq hc.swap ((P.mem_swap_D).2 hx) le_rfl (P.sol_swap hu)
    (fun i y => hu0 (Fin.rev i) y) (fun i X hX => hb (Fin.rev i) X hX)
  funext i
  ext y
  rw [he i y]
  exact (P.pmap_eq hc hx le_rfl hu hu0 hb (Fin.rev i) y).symm

/-- **Iterates commute with the exchange.** -/
theorem iter_swap (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D) (n : ℕ) :
    (P.swap.pmap (sw σ) m)^[n] (sw x) = sw ((P.pmap σ m)^[n] x) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      P.pmap_swap hc (P.iter_mem hc hx n)]

/-- The first species vanishes along the orbit if its data vanish. -/
theorem pmap_fst_eq_zero (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx0 : x 0 = 0) : P.pmap σ m x 0 = 0 := by
  have h := P.swap.pmap_snd_eq_zero hc.swap ((P.mem_swap_D).2 hx) hx0
  rw [P.pmap_swap hc hx] at h
  exact h

theorem iter_fst (hc : CompCoef Ω σ m) {x : Fin 2 → C(closure Ω, ℝ)} (hx : x ∈ P.D)
    (hx0 : x 0 = 0) (n : ℕ) : (P.pmap σ m)^[n] x 0 = 0 := by
  have h := P.swap.iter_snd hc.swap ((P.mem_swap_D).2 hx) hx0 n
  rw [P.iter_swap hc hx n] at h
  exact h

theorem mem_D_snd_iff {θ : C(closure Ω, ℝ)} :
    (![0, θ] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ↔
      (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.swap.D := by
  rw [show (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) = sw ![0, θ] from (sw_vec _ _).symm,
    P.mem_swap_D]

theorem fix_snd_iff (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![0, θ] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) :
    P.pmap σ m ![0, θ] = ![0, θ] ↔ P.swap.pmap (sw σ) m ![θ, 0] = ![θ, 0] := by
  rw [show (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) = sw ![0, θ] from (sw_vec _ _).symm,
    P.pmap_swap hc hθ]
  constructor
  · intro h; rw [h]
  · intro h
    have := congrArg sw h
    simpa only [sw_sw] using this

/-- **The maximal state of the second logistic equation** (transport of `exists_upper_fix`). -/
theorem exists_upper_fix_snd [CompactSpace (closure Ω)] (hc : CompCoef Ω σ m) {M : ℝ}
    (hM : 0 ≤ M) (hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M) :
    ∃ θ : C(closure Ω, ℝ), (![0, θ] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![0, θ] = ![0, θ] ∧ (∀ y, θ y ≤ M) ∧
      Tendsto (fun n => (P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M]) atTop
        (𝓝 ![0, θ]) ∧
      ∀ n y, θ y ≤ (P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M] 1 y := by
  obtain ⟨θ, hθD, hfix, hθM, hlim, hle⟩ := P.swap.exists_upper_fix hc.swap hM hmM
  have hθD' : (![0, θ] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := (P.mem_D_snd_iff).2 hθD
  have hMD : (![0, ContinuousMap.const (closure Ω) M] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
    rw [← P.mem_swap_D, sw_vec]; exact P.swap.const_axis_mem_D hM
  have hit : ∀ n, (P.swap.pmap (sw σ) m)^[n] ![ContinuousMap.const (closure Ω) M, 0] =
      sw ((P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M]) := fun n => by
    rw [← P.iter_swap hc hMD n, sw_vec]
  refine ⟨θ, hθD', (P.fix_snd_iff hc hθD').2 hfix, hθM, ?_, fun n y => ?_⟩
  · rw [← tendsto_sw_iff, sw_vec]
    simpa only [hit] using hlim
  · have := hle n y
    rw [hit n] at this
    exact this

/-- **Comparison with the maximal state** on the axis `x_0 = 0`. -/
theorem fix_le_upper_snd [CompactSpace (closure Ω)] (hc : CompCoef Ω σ m)
    {θ θp : C(closure Ω, ℝ)} (hθ : (![0, θ] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hfix : P.pmap σ m ![0, θ] = ![0, θ]) {M : ℝ} (hM : 0 ≤ M) (hθM : ∀ y, θ y ≤ M)
    (hlim : Tendsto (fun n => (P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M]) atTop
      (𝓝 ![0, θp])) : ∀ y, θ y ≤ θp y := by
  have hMD : (![0, ContinuousMap.const (closure Ω) M] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D := by
    rw [← P.mem_swap_D, sw_vec]; exact P.swap.const_axis_mem_D hM
  refine P.swap.fix_le_upper hc.swap ((P.mem_D_snd_iff).1 hθ) ((P.fix_snd_iff hc hθ).1 hfix)
    hM hθM ?_
  have hit : ∀ n, (P.swap.pmap (sw σ) m)^[n] ![ContinuousMap.const (closure Ω) M, 0] =
      sw ((P.pmap σ m)^[n] ![0, ContinuousMap.const (closure Ω) M]) := fun n => by
    rw [← P.iter_swap hc hMD n, sw_vec]
  simp only [hit]
  rw [show (![θp, 0] : Fin 2 → C(closure Ω, ℝ)) = sw ![0, θp] from (sw_vec _ _).symm]
  exact (tendsto_sw_iff).2 hlim

/-- **Uniqueness of the nonzero states of the second logistic equation.** -/
theorem fix_unique_snd [CompactSpace (closure Ω)] (hΩ : IsSmoothConnectedDomain Ω)
    (hd : 0 < d 1) (hσ1 : 0 < σ 1) (hc : CompCoef Ω σ m) {θ₁ θ₂ : C(closure Ω, ℝ)}
    (hθ₁ : (![0, θ₁] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hθ₂ : (![0, θ₂] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hfix₁ : P.pmap σ m ![0, θ₁] = ![0, θ₁]) (hfix₂ : P.pmap σ m ![0, θ₂] = ![0, θ₂])
    (hne₁ : θ₁ ≠ 0) (hne₂ : θ₂ ≠ 0) : θ₁ = θ₂ :=
  P.swap.fix_unique hΩ hd hσ1 hc.swap ((P.mem_D_snd_iff).1 hθ₁) ((P.mem_D_snd_iff).1 hθ₂)
    ((P.fix_snd_iff hc hθ₁).1 hfix₁) ((P.fix_snd_iff hc hθ₂).1 hfix₂) hne₁ hne₂

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
