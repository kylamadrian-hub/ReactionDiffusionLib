/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Existence
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.TimeCutoff
public import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Gauge
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic

/-!
# Operations on lifts; the space of liftable initial values (internal)

* `IsLift.zero`, `IsLift.add`, `IsLift.smul`: lifts form a vector space.
* `IsLift.cutoff`: multiplying a lift by the time cut-off `η = 1 − cutUp (T/16) (T/8)` gives a
  lift with the same initial value that vanishes for `t ≥ T/8`.
* `liftSet Ω β γ q T`: the real initial values `u₀ ∈ C(Ω̄)` of lifts (a submodule).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {γ : ℝ × (Fin N → ℝ) → ℝ} {q T : ℝ}

namespace IsLift

theorem zero : IsLift Ω β γ q T 0 0 0 0 0 := by
  refine ⟨IsW12pSobolev.zero _ _, continuousOn_const, ae_of_all _ fun X => rfl,
    0, continuousOn_const, fun X _ => rfl, ae_of_all _ fun z => ?_⟩
  simp

theorem add {v vt w wt : ℝ × (Fin N → ℝ) → ℂ} {vx wx : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {vxx wxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ} {V W : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (h1 : IsLift Ω β γ q T v vt vx vxx V) (h2 : IsLift Ω β γ q T w wt wx wxx W) :
    IsLift Ω β γ q T (v + w) (vt + wt) (vx + wx) (vxx + wxx) (V + W) := by
  obtain ⟨G1, hG1c, hG10, hG1a⟩ := h1.bc
  obtain ⟨G2, hG2c, hG20, hG2a⟩ := h2.bc
  refine ⟨h1.sob.add h2.sob, h1.cont.add h2.cont, ?_, G1 + G2, hG1c.add hG2c,
    fun X hX => by simp [hG10 X hX, hG20 X hX], ?_⟩
  · filter_upwards [h1.ae, h2.ae] with X hX1 hX2
    simp only [Pi.add_apply, Function.comp_apply] at hX1 hX2 ⊢
    rw [hX1, hX2]
  · filter_upwards [hG1a, hG2a] with X hX1 hX2
    simp only [Pi.add_apply, Function.comp_apply] at hX1 hX2 ⊢
    rw [← hX1, ← hX2]
    simp only [mul_add, Finset.sum_add_distrib]
    ring

theorem smul {v vt : ℝ × (Fin N → ℝ) → ℂ} {vx : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ} {V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (h : IsLift Ω β γ q T v vt vx vxx V) (c : ℂ) :
    IsLift Ω β γ q T (c • v) (c • vt) (c • vx) (c • vxx) (c • V) := by
  obtain ⟨G, hGc, hG0, hGa⟩ := h.bc
  refine ⟨h.sob.const_smul c, continuousOn_const.smul h.cont, ?_, c • G,
    continuousOn_const.smul hGc, fun X hX => by simp [hG0 X hX], ?_⟩
  · filter_upwards [h.ae] with X hX
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hX ⊢
    rw [hX]
  · filter_upwards [hGa] with X hX
    simp only [Pi.smul_apply, Function.comp_apply, smul_eq_mul] at hX ⊢
    rw [← hX, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring

/-- **Cut-off of a lift**: `η(t) v` with `η = cutDown T` is a lift with initial value `V(·, 0)`
that vanishes for `t ≥ T/8`. -/
theorem cutoff (hΩ : IsOpen Ω) (hT : 0 < T) {v vt : ℝ × (Fin N → ℝ) → ℂ}
    {vx : Fin N → ℝ × (Fin N → ℝ) → ℂ} {vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ} (h : IsLift Ω β γ q T v vt vx vxx V) :
    IsLift Ω β γ q T (fun z => (cutDown T z.1 : ℂ) * v z)
      (fun z => (cutDown T z.1 : ℂ) * vt z + ((deriv (cutDown T) z.1 : ℝ) : ℂ) * v z)
      (fun i z => (cutDown T z.1 : ℂ) * vx i z) (fun i j z => (cutDown T z.1 : ℂ) * vxx i j z)
      (fun X => (cutDown T X.2 : ℂ) * V X) := by
  obtain ⟨C, hC⟩ := exists_cutDown_bound hT
  have hQm : MeasurableSet (parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T}) :=
    measurableSet_cyl hΩ T
  have hηc : Continuous fun X : EuclideanSpace ℝ (Fin N) × ℝ => (cutDown T X.2 : ℂ) :=
    Complex.continuous_ofReal.comp ((contDiff_cutDown T).continuous.comp continuous_snd)
  obtain ⟨G, hGc, hG0, hGa⟩ := h.bc
  refine ⟨IVP.IsW12pSobolev.timeMul hQm (contDiff_cutDown T) (fun z _ => hC z.1) h.sob,
    hηc.continuousOn.mul h.cont, ?_, fun X => (cutDown T X.2 : ℂ) * G X,
    hηc.continuousOn.mul hGc, fun X hX => by simp [hG0 X hX], ?_⟩
  · filter_upwards [h.ae] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [hX]
    rfl
  · filter_upwards [hGa] with X hX
    simp only [Function.comp_apply] at hX ⊢
    rw [← hX, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by simp only [toTimeFirst]; ring
    · simp only [toTimeFirst]; ring

theorem cutoff_zero (hT : 0 < T) {V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (x : EuclideanSpace ℝ (Fin N)) : (cutDown T (x, (0 : ℝ)).2 : ℂ) * V (x, 0) = V (x, 0) := by
  rw [cutDown_of_le hT (by simp only; linarith)]
  simp

end IsLift

/-- **Liftable initial values**: real `u₀ ∈ C(Ω̄)` that are the initial values of lifts. -/
def liftSet (Ω : Set (EuclideanSpace ℝ (Fin N))) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ)
    (γ : ℝ × (Fin N → ℝ) → ℝ) (q T : ℝ) : Submodule ℝ C(closure Ω, ℝ) where
  carrier := {u₀ | ∃ (v vt : ℝ × (Fin N → ℝ) → ℂ) (vx : Fin N → ℝ × (Fin N → ℝ) → ℂ)
    (vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
    IsLift Ω β γ q T v vt vx vxx V ∧ ∀ x : closure Ω, V (x, 0) = ((u₀ x : ℝ) : ℂ)}
  zero_mem' := ⟨0, 0, 0, 0, 0, IsLift.zero, fun x => by simp⟩
  add_mem' := by
    rintro f g ⟨v, vt, vx, vxx, V, hV, hV0⟩ ⟨w, wt, wx, wxx, W, hW, hW0⟩
    exact ⟨_, _, _, _, _, hV.add hW, fun x => by simp [hV0 x, hW0 x]⟩
  smul_mem' := by
    rintro μ f ⟨v, vt, vx, vxx, V, hV, hV0⟩
    exact ⟨_, _, _, _, _, hV.smul (μ : ℂ), fun x => by simp [hV0 x]⟩

theorem mem_liftSet {u₀ : C(closure Ω, ℝ)} :
    u₀ ∈ liftSet Ω β γ q T ↔ ∃ (v vt : ℝ × (Fin N → ℝ) → ℂ) (vx : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
      IsLift Ω β γ q T v vt vx vxx V ∧ ∀ x : closure Ω, V (x, 0) = ((u₀ x : ℝ) : ℂ) := Iff.rfl

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
