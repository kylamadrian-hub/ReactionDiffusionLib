/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ApproxC21
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.IsW12pSobolev
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Compactly supported `C^{2,1}` functions are in Krylov's `W^{1,2}_p`

Krylov's class `W^{1,2}_p(Q)` (GSM 96, Definition 2.2.1, encoded as
`ReactionDiffusionLib.Krylov.IsW12pSobolev`) asks for a defining sequence in `C^{1,2}(Q̄)`
(`Krylov.IsC12BarWitness`). A compactly supported function with continuous classical
derivatives is its own (constant) defining sequence:

* `isW12pSobolev_of_compact`: on Krylov's carrier `ℝ × ℝ^N` (time first, complex values);
* `isW12pSobolev_kLift`: for `θ ∈ C^{2,1}(V)` on `ℝ^N × ℝ` (Lam–Lou, Definition 1.1.1) with
  compact support in `V`, the lift `(t, x) ↦ θ(x, τ + σ t)`, `σ ≠ 0`, with its classical
  derivatives. The choice `σ = −1` turns a forward equation in `θ` into Krylov's backward form.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  p. 46 and Definition 2.2.1, p. 51.
* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Definition
  1.1.1, pp. 4–5.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology MeasureTheory ReactionDiffusionLib.Krylov

section Krylov

variable {d : ℕ}

theorem isBddContExtendsToClosure_of_compact {Q : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    IsBddContExtendsToClosure Q g := by
  obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hc
  exact ⟨⟨C, fun z _ => hC z⟩, hg.continuousOn, g, hg.continuousOn, fun _ _ => rfl⟩

theorem memLp_restrict_of_compact {p : ENNReal} (Q : Set (ℝ × (Fin d → ℝ)))
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Continuous g) (hc : HasCompactSupport g) :
    MemLp g p (volume.restrict Q) :=
  (hg.memLp_of_hasCompactSupport hc).restrict Q

/-- **A compactly supported function with continuous classical derivatives is in
`W^{1,2}_p(Q)`**, with Sobolev derivatives the classical ones (its own defining sequence). -/
theorem isW12pSobolev_of_compact {p : ENNReal} {Q : Set (ℝ × (Fin d → ℝ))}
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : Continuous v) (hvt : Continuous vt) (hvx : ∀ i, Continuous (vx i))
    (hvxx : ∀ i j, Continuous (vxx i j)) (hcv : HasCompactSupport v)
    (hcvt : HasCompactSupport vt) (hcvx : ∀ i, HasCompactSupport (vx i))
    (hcvxx : ∀ i j, HasCompactSupport (vxx i j))
    (hdt : ∀ z ∈ Q, HasDerivAt (fun s : ℝ => v (s, z.2)) (vt z) z.1)
    (hdx : ∀ i, ∀ z ∈ Q,
      HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) (vx i z) (z.2 i))
    (hdxx : ∀ i j, ∀ z ∈ Q,
      HasDerivAt (fun s : ℝ => vx i (z.1, Function.update z.2 j s)) (vxx i j z) (z.2 j)) :
    IsW12pSobolev p Q v vt vx vxx := by
  have hW : IsC12BarWitness Q v vt vx vxx :=
    ⟨hdt, hdx, hdxx, isBddContExtendsToClosure_of_compact hv hcv,
      isBddContExtendsToClosure_of_compact hvt hcvt,
      fun i => isBddContExtendsToClosure_of_compact (hvx i) (hcvx i),
      fun i j => isBddContExtendsToClosure_of_compact (hvxx i j) (hcvxx i j)⟩
  have hL : MemLp v p (volume.restrict Q) ∧ MemLp vt p (volume.restrict Q) ∧
      (∀ i, MemLp (vx i) p (volume.restrict Q)) ∧ ∀ i j, MemLp (vxx i j) p (volume.restrict Q) :=
    ⟨memLp_restrict_of_compact Q hv hcv, memLp_restrict_of_compact Q hvt hcvt,
      fun i => memLp_restrict_of_compact Q (hvx i) (hcvx i),
      fun i j => memLp_restrict_of_compact Q (hvxx i j) (hcvxx i j)⟩
  exact ⟨hL.1, hL.2.1, hL.2.2.1, hL.2.2.2, fun _ => v, fun _ => vt, fun _ => vx, fun _ => vxx,
    fun _ => hW, fun _ => hL, by simp, by simp, fun i => by simp, fun i j => by simp⟩

end Krylov

section Lift

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The lift of `g` on `ℝ^N × ℝ` to Krylov's carrier, with the time change `t ↦ τ + σ t`:
`(t, x) ↦ g(x, τ + σ t)`, as a complex function. -/
noncomputable def kLift (g : E × ℝ → ℝ) (σ τ : ℝ) (z : ℝ × (Fin N → ℝ)) : ℂ :=
  (g (WithLp.toLp 2 z.2, τ + σ * z.1) : ℂ)

theorem continuous_kLift {g : E × ℝ → ℝ} (hg : Continuous g) (σ τ : ℝ) :
    Continuous (kLift g σ τ) := by
  unfold kLift
  fun_prop

theorem hasCompactSupport_kLift {g : E × ℝ → ℝ} (hg : HasCompactSupport g) {σ : ℝ}
    (hσ : σ ≠ 0) (τ : ℝ) : HasCompactSupport (kLift g σ τ) := by
  set ψ : E × ℝ → ℝ × (Fin N → ℝ) := fun X => ((X.2 - τ) / σ, WithLp.ofLp X.1) with hψ
  have hψc : Continuous ψ := by
    simp only [hψ]
    fun_prop
  refine HasCompactSupport.intro (hg.image hψc) fun z hz => ?_
  have hz' : ((WithLp.toLp 2 z.2, τ + σ * z.1) : E × ℝ) ∉ tsupport g := fun h => hz
    ⟨_, h, by simp only [hψ]; ext <;> simp [hσ]⟩
  simp [kLift, image_eq_zero_of_notMem_tsupport hz']

theorem toLp_update (y : Fin N → ℝ) (i : Fin N) (s : ℝ) :
    WithLp.toLp 2 (Function.update y i s) =
      WithLp.toLp 2 y + (s - y i) • EuclideanSpace.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk
    simp
  · simp [hk]

/-- A coordinate-line derivative of a lift, from the derivative along `s ↦ x + s e_i`. -/
theorem hasDerivAt_kLift_space {g gi : E × ℝ → ℝ} (i : Fin N)
    (hg : ∀ (x : E) (t s₀ : ℝ), HasDerivAt (fun s : ℝ => g (x + s • EuclideanSpace.single i 1, t))
      (gi (x + s₀ • EuclideanSpace.single i 1, t)) s₀)
    (σ τ : ℝ) (z : ℝ × (Fin N → ℝ)) :
    HasDerivAt (fun s : ℝ => kLift g σ τ (z.1, Function.update z.2 i s))
      (kLift gi σ τ z) (z.2 i) := by
  have h1 := (hg (WithLp.toLp 2 z.2) (τ + σ * z.1) (z.2 i - z.2 i)).comp_sub_const (z.2 i)
    (z.2 i)
  rw [sub_self, zero_smul, add_zero] at h1
  have h2 := h1.ofReal_comp
  convert h2 using 1
  · funext s
    simp only [kLift, toLp_update]
  · rfl

/-- The time derivative of a lift. -/
theorem hasDerivAt_kLift_time {g gt : E × ℝ → ℝ}
    (hg : ∀ (x : E) (t : ℝ), HasDerivAt (fun s : ℝ => g (x, s)) (gt (x, t)) t)
    (σ τ : ℝ) (z : ℝ × (Fin N → ℝ)) :
    HasDerivAt (fun s : ℝ => kLift g σ τ (s, z.2)) (kLift (fun X => σ * gt X) σ τ z) z.1 := by
  have hl : HasDerivAt (fun s : ℝ => τ + σ * s) σ z.1 := by
    simpa using ((hasDerivAt_id' z.1).const_mul σ).const_add τ
  have h1 := ((hg (WithLp.toLp 2 z.2) (τ + σ * z.1)).comp z.1 hl).ofReal_comp
  convert h1 using 1
  · rfl
  · simp only [kLift]
    push_cast
    ring

variable {V : Set (E × ℝ)} {θ : E × ℝ → ℝ}

/-- **A compactly supported `C^{2,1}` function, lifted to Krylov's carrier, is in
`W^{1,2}_p(Q)`** for every `Q` and `p`, with Sobolev derivatives the classical ones:
`∂_t = σ θ_t`, `D_i = D_i θ`, `D_j D_i = D_j D_i θ`, evaluated at `(x, τ + σ t)`. -/
theorem isW12pSobolev_kLift (hθ : IsC21On V θ) (hc : HasCompactSupport θ)
    (hs : tsupport θ ⊆ V) {σ : ℝ} (hσ : σ ≠ 0) (τ : ℝ) (p : ENNReal)
    (Q : Set (ℝ × (Fin N → ℝ))) :
    IsW12pSobolev p Q (kLift θ σ τ) (kLift (fun X => σ * c21T θ X) σ τ)
      (fun i => kLift (c21X θ i) σ τ) (fun i j => kLift (c21XX θ i j) σ τ) := by
  have hU := IsC21On.univ_of_tsupport_subset hθ hs
  have hθc : Continuous θ := (IsC21On.contDiff_of_univ hU).continuous
  refine isW12pSobolev_of_compact (continuous_kLift hθc σ τ)
    (continuous_kLift (continuous_const.mul (continuous_c21T hU)) σ τ)
    (fun i => continuous_kLift (continuous_c21X hU i) σ τ)
    (fun i j => continuous_kLift (continuous_c21XX hU i j) σ τ)
    (hasCompactSupport_kLift hc hσ τ)
    (hasCompactSupport_kLift ((hasCompactSupport_c21T hc).mul_left) hσ τ)
    (fun i => hasCompactSupport_kLift (hasCompactSupport_c21X hc i) hσ τ)
    (fun i j => hasCompactSupport_kLift (hasCompactSupport_c21XX hc i j) hσ τ)
    (fun z _ => hasDerivAt_kLift_time (hasDerivAt_c21T hU) σ τ z)
    (fun i z _ => hasDerivAt_kLift_space i (hasDerivAt_c21X hU i) σ τ z)
    (fun i j z _ => hasDerivAt_kLift_space j (hasDerivAt_c21XX hU i j) σ τ z)

end Lift

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
