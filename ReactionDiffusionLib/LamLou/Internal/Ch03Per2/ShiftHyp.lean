/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic

/-!
# The hypotheses of Theorem 3.2.1 for the time-translated system (internal)

For `T`-periodic data the translated coefficients `a_k(· + (0, s))`, `b_k(· + (0, s))`,
`p_k(· + (0, s))`, `p⁰_k(· + (0, s))`, `C(· + (0, s))` satisfy the hypotheses of
Theorem 3.2.1 again (`shift_hyp`): continuity on `Ω̄ × ℝ` and the pointwise conditions for all
times follow from `[0, T]` by periodicity (`Ch02Eig.continuousOn_univ_of_periodic`,
`Ch02Eig.forall_of_periodic_Ioc`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per2.shift_hyp`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou.Internal.Ch02Eig

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ}

theorem add_shift (x : EuclideanSpace ℝ (Fin N)) (t s : ℝ) :
    ((x, t) : EuclideanSpace ℝ (Fin N) × ℝ) + ((0 : EuclideanSpace ℝ (Fin N)), s) =
      (x, t + s) := by
  ext <;> simp

/-- **The hypotheses of Theorem 3.2.1 for the time-translated system.** -/
theorem shift_hyp (s : ℝ) (hT : 0 < T)
    (hset : ∀ k, LamLou.IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ C X k l) :
    (∀ k, LamLou.IsParabolicObliqueSetting Ω T
      (fun X => a k (X + ((0 : EuclideanSpace ℝ (Fin N)), s)))
      (fun X => b k (X + ((0 : EuclideanSpace ℝ (Fin N)), s))) (fun _ => 0)
      (fun X => p k (X + ((0 : EuclideanSpace ℝ (Fin N)), s)))
      (fun X => p0 k (X + ((0 : EuclideanSpace ℝ (Fin N)), s)))) ∧
    ContinuousOn (fun X => C (X + ((0 : EuclideanSpace ℝ (Fin N)), s)))
      (closure Ω ×ˢ Icc 0 T) ∧
    (∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k ((x, t + T) + ((0 : EuclideanSpace ℝ (Fin N)), s)) =
          a k ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s)) ∧
        b k ((x, t + T) + ((0 : EuclideanSpace ℝ (Fin N)), s)) =
          b k ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s))) ∧
        C ((x, t + T) + ((0 : EuclideanSpace ℝ (Fin N)), s)) =
          C ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s))) ∧
    (∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k ((x, t + T) + ((0 : EuclideanSpace ℝ (Fin N)), s)) =
          p k ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s)) ∧
        p0 k ((x, t + T) + ((0 : EuclideanSpace ℝ (Fin N)), s)) =
          p0 k ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s))) ∧
    (∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s' : ℝ,
      ‖p k ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s)) -
          p k ((y, s') + ((0 : EuclideanSpace ℝ (Fin N)), s))‖ ≤
        L * (dist x y + |t - s'| ^ θ) ∧
      |p0 k ((x, t) + ((0 : EuclideanSpace ℝ (Fin N)), s)) -
          p0 k ((y, s') + ((0 : EuclideanSpace ℝ (Fin N)), s))| ≤
        L * (dist x y + |t - s'| ^ θ)) ∧
    (∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T,
      0 ≤ C (X + ((0 : EuclideanSpace ℝ (Fin N)), s)) k l) := by
  have hm : MapsTo (fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      X + ((0 : EuclideanSpace ℝ (Fin N)), s)) (closure Ω ×ˢ Icc 0 T) (closure Ω ×ˢ univ) :=
    fun X hX => ⟨by simpa using hX.1, mem_univ _⟩
  have hsc : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ =>
      X + ((0 : EuclideanSpace ℝ (Fin N)), s) := continuous_id.add continuous_const
  have hCu : ContinuousOn C (closure Ω ×ˢ univ) :=
    continuousOn_univ_of_periodic isClosed_closure hT hC fun x hx t => (hper x hx t).2
  refine ⟨fun k => ?_, hCu.comp hsc.continuousOn hm, fun x hx t => ⟨fun k => ?_, ?_⟩,
    fun k x hx t => ?_, fun k => ?_, fun k l hkl X hX => ?_⟩
  · obtain ⟨⟨hΩ, -, ha, hb, -, lam0, hlam0, hell⟩, hobl, hp0⟩ := hset k
    have hau : ContinuousOn (a k) (closure Ω ×ˢ univ) :=
      continuousOn_univ_of_periodic isClosed_closure hT ha fun x hx t => ((hper x hx t).1 k).1
    have hbu : ContinuousOn (b k) (closure Ω ×ˢ univ) :=
      continuousOn_univ_of_periodic isClosed_closure hT hb fun x hx t => ((hper x hx t).1 k).2
    refine ⟨⟨hΩ, hT, hau.comp hsc.continuousOn hm, hbu.comp hsc.continuousOn hm,
      continuousOn_const, lam0, hlam0, ?_⟩, ?_, ?_⟩
    · rintro ⟨x, t⟩ ⟨hx, -⟩ ξ
      dsimp only
      rw [add_shift]
      exact forall_of_periodic_Ioc (S := Ω) (f := a k) hT
        (fun x hx t => ((hper x (subset_closure hx) t).1 k).1)
        (P := fun _ A => ∀ ξ : EuclideanSpace ℝ (Fin N),
          lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j)
        (fun x hx s' hs' => hell (x, s') ⟨hx, hs'⟩) x hx (t + s) ξ
    · rintro ⟨x, t⟩ ⟨hx, -⟩
      dsimp only
      rw [add_shift]
      exact forall_of_periodic_Icc (S := frontier Ω) (f := p k) hT
        (fun x hx t => (hpper k x hx t).1)
        (P := fun x v => 0 < inner ℝ v (-inwardUnitNormal Ω x))
        (fun x hx s' hs' => hobl (x, s') ⟨hx, hs'⟩) x hx (t + s)
    · rintro ⟨x, t⟩ ⟨hx, -⟩
      dsimp only
      rw [add_shift]
      exact forall_of_periodic_Icc (S := frontier Ω) (f := p0 k) hT
        (fun x hx t => (hpper k x hx t).2) (P := fun _ v => 0 ≤ v)
        (fun x hx s' hs' => hp0 (x, s') ⟨hx, hs'⟩) x hx (t + s)
  · rw [add_shift, add_shift, show t + T + s = t + s + T by ring]
    exact (hper x hx (t + s)).1 k
  · rw [add_shift, add_shift, show t + T + s = t + s + T by ring]
    exact (hper x hx (t + s)).2
  · rw [add_shift, add_shift, show t + T + s = t + s + T by ring]
    exact hpper k x hx (t + s)
  · obtain ⟨θ, L, h1, h2, h⟩ := hp k
    refine ⟨θ, L, h1, h2, fun x hx y hy t s' => ?_⟩
    rw [add_shift, add_shift]
    have := h x hx y hy (t + s) (s' + s)
    rwa [show t + s - (s' + s) = t - s' by ring] at this
  · obtain ⟨x, t⟩ := X
    rw [add_shift]
    exact forall_of_periodic_Ioc (S := Ω) (f := C) hT
      (fun x hx t => (hper x (subset_closure hx) t).2) (P := fun _ A => 0 ≤ A k l)
      (fun x hx s' hs' => hcoop k l hkl (x, s') ⟨hx, hs'⟩) x hX.1 (t + s)

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
