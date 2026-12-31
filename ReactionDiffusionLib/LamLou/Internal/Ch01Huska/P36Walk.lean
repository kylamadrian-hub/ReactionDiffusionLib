/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Ctx

/-!
# Chains of interior expansion steps (internal)

* `pos_chain`: an abstract chain of positivity statements `v ≥ γⁱ m` on `Aᵢ × {tᵢ}`.
* `p36_walk`: under `P36Hyp`, a sequence of centres `cᵢ` and radii `ρᵢ ≤ 1` with
  `B̄(cᵢ, ρᵢ) ⊆ Ω`, `B(cᵢ, 2ρᵢ) ⊆ B(x₀, 4r)`, `B(c_{i+1}, ρ_{i+1}/8) ⊆ B̄(cᵢ, ρᵢ/2)`, and
  times with `t_{i+1} − tᵢ ∈ [47ρᵢ²/(64N_b), 63ρᵢ²/(64N_b)]`, all windows inside
  `(t₀ − 16r², t₀)`: if `v ≥ m` on
  `B(c₀, ρ₀/8)` at time `t₀'`, then `v ≥ γⁱ m` on `B(cᵢ, ρᵢ/8)` at time `tᵢ`, and on
  `B̄(c_L, ρ_L/2)` during the last window.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.pos_chain`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.p36_walk`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology RealInnerProductSpace

/-- **An abstract chain of positivity statements.** -/
theorem pos_chain {α : Type*} {v : α × ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (A : ℕ → Set α)
    (ts : ℕ → ℝ) (L : ℕ) (m : ℝ) (hm : 0 ≤ m)
    (hstep : ∀ i < L, ∀ k, 0 ≤ k → (∀ x ∈ A i, k ≤ v (x, ts i)) →
      ∀ x ∈ A (i + 1), γ * k ≤ v (x, ts (i + 1)))
    (h0 : ∀ x ∈ A 0, m ≤ v (x, ts 0)) :
    ∀ i ≤ L, ∀ x ∈ A i, γ ^ i * m ≤ v (x, ts i) := by
  intro i
  induction i with
  | zero => intro _ x hx; simpa using h0 x hx
  | succ i ih =>
    intro hi x hx
    have hiL : i < L := Nat.lt_of_succ_le hi
    have := hstep i hiL (γ ^ i * m) (by positivity) (ih hiL.le) x hx
    calc γ ^ (i + 1) * m = γ * (γ ^ i * m) := by ring
      _ ≤ _ := this

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The conclusion of `p36_walk` for given constants `N_b`, `γ₂`. -/
@[expose] def P36WalkProp (lam Λ Nb γ₂ : ℝ) : Prop :=
      ∀ (Ω : Set 𝔼) (κ : ℝ) (ω : ℝ → ℝ) (r : ℝ) (X₀ : 𝔼 × ℝ)
        (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ),
      P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v →
      ∀ (cs : ℕ → 𝔼) (ρs ts : ℕ → ℝ) (L : ℕ) (m : ℝ), 0 ≤ m →
      (∀ i ≤ L, 0 < ρs i ∧ ρs i ≤ 1) →
      (∀ i ≤ L, closedBall (cs i) (ρs i) ⊆ Ω) →
      (∀ i ≤ L, ball (cs i) (2 * ρs i) ⊆ ball X₀.1 (4 * r)) →
      (∀ i < L, ball (cs (i + 1)) (ρs (i + 1) / 8) ⊆ closedBall (cs i) (ρs i / 2)) →
      (∀ i < L, ts (i + 1) ∈ Icc (ts i + ρs i ^ 2 * (47 / 64) / Nb)
        (ts i + ρs i ^ 2 * (63 / 64) / Nb)) →
      X₀.2 - (4 * r) ^ 2 < ts 0 → (∀ i ≤ L, ts i + ρs i ^ 2 * (63 / 64) / Nb < X₀.2) →
      (∀ x ∈ ball (cs 0) (ρs 0 / 8), m ≤ v (x, ts 0)) →
      (∀ i ≤ L, ∀ x ∈ ball (cs i) (ρs i / 8), γ₂ ^ i * m ≤ v (x, ts i)) ∧
      ∀ x ∈ closedBall (cs L) (ρs L / 2),
        ∀ s ∈ Icc (ts L + ρs L ^ 2 * (47 / 64) / Nb) (ts L + ρs L ^ 2 * (63 / 64) / Nb),
          γ₂ ^ (L + 1) * m ≤ v (x, s)

/-- **A walk of interior expansion steps.** -/
theorem p36_walk (hN : 0 < n) {lam Λ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ Nb : ℝ, 1 ≤ Nb ∧ ∃ γ₂ : ℝ, 0 < γ₂ ∧ @P36WalkProp n lam Λ Nb γ₂ := by
  obtain ⟨Nb, hNb1, γ₀, hγ₀, hstep⟩ := p36_step hN hlam hΛ
  refine ⟨Nb, hNb1, γ₀ * (1 / 2) ^ 4, by positivity, ?_⟩
  unfold P36WalkProp
  intro Ω κ ω r X₀ a b p c p0 v h cs ρs ts L m hm hρ hcl hB hnest hts ht0 htL h0
  have hNb0 : 0 < Nb := by linarith
  set e : 𝔼 := EuclideanSpace.single ⟨0, hN⟩ 1 with he
  have he1 : ‖e‖ = 1 := by rw [he]; simp
  -- the times are increasing
  have hmono : ∀ i ≤ L, ts 0 ≤ ts i := by
    intro i
    induction i with
    | zero => intro _; exact le_rfl
    | succ i ih =>
      intro hi
      have h1 := (hts i (Nat.lt_of_succ_le hi)).1
      have : 0 ≤ ρs i ^ 2 * (47 / 64) / Nb := by positivity
      linarith [ih (Nat.le_of_succ_le hi)]
  have hend := htL
  -- one step
  have hone : ∀ i ≤ L, ∀ k, 0 ≤ k → (∀ x ∈ ball (cs i) (ρs i / 8), k ≤ v (x, ts i)) →
      ∀ x ∈ closedBall (cs i) (ρs i / 2),
        ∀ s ∈ Icc (ts i + ρs i ^ 2 * (47 / 64) / Nb) (ts i + ρs i ^ 2 * (63 / 64) / Nb),
          γ₀ * (1 / 2) ^ 4 * k ≤ v (x, s) := by
    intro i hi k hk hk0 x hx s hs
    obtain ⟨hρ0, hρ1⟩ := hρ i hi
    have hclΩ : closedBall (cs i) (ρs i) ⊆ Ω := hcl i hi
    have hxcl : x ∈ closure (Ω ∩ ball (cs i) (2 * ρs i)) := by
      refine subset_closure ⟨hclΩ (closedBall_subset_closedBall (by linarith) hx), ?_⟩
      rw [mem_ball]; rw [mem_closedBall] at hx; linarith
    have hxn : ‖x - cs i‖ ^ 2 ≤ ρs i ^ 2 * (1 - 1 / 2) := by
      rw [mem_closedBall, dist_eq_norm] at hx
      have := pow_le_pow_left₀ (norm_nonneg _) hx 2
      nlinarith
    have h63 : ρs i ^ 2 * (63 / 64 - 1 / 2 / 2) = ρs i ^ 2 * (47 / 64) := by ring
    refine hstep Ω κ ω r X₀ a b p c p0 v h (cs i) e (ρs i) (ts i) k (1 / 2) hρ0 hρ1 he1 hk
      (by norm_num) (by norm_num) (hB i hi) (ht0.trans_le (hmono i hi)) (hend i hi) ?_ ?_ x
      hxcl hxn s (by rw [h63]; exact hs)
    · intro X hX
      exfalso
      have hXΩ : X.1 ∈ Ω := hclΩ hX.1.2
      have hXf := hX.1.1
      rw [h.hΩ.isOpen.frontier_eq] at hXf
      exact hXf.2 hXΩ
    · intro y _ hy
      exact hk0 y (by rw [mem_ball, dist_eq_norm]; exact hy)
  refine ⟨?_, ?_⟩
  · refine pos_chain (by positivity) (fun i => ball (cs i) (ρs i / 8)) ts L m hm ?_ h0
    intro i hi k hk hk0 x hx
    exact hone i hi.le k hk hk0 x (hnest i hi hx) (ts (i + 1)) (hts i hi)
  · intro x hx s hs
    have hch := pos_chain (v := v) (by positivity : (0 : ℝ) ≤ γ₀ * (1 / 2) ^ 4)
      (fun i => ball (cs i) (ρs i / 8)) ts L m hm (fun i hi k hk hk0 x hx =>
        hone i hi.le k hk hk0 x (hnest i hi hx) (ts (i + 1)) (hts i hi)) h0 L le_rfl
    have := hone L le_rfl _ (by positivity) hch x hx s hs
    calc (γ₀ * (1 / 2) ^ 4) ^ (L + 1) * m = γ₀ * (1 / 2) ^ 4 * ((γ₀ * (1 / 2) ^ 4) ^ L * m) := by
          ring
      _ ≤ _ := this

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
