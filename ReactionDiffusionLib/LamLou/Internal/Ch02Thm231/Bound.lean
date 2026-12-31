/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.CoexFix
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225If
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompStrong
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Theorem 2.3.1: a priori bound of periodic coexistence states (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5: "by the maximum principle, `‖u_k‖ + ‖v_k‖ ≤ 2‖m‖`").
A nonnegative `1`-periodic periodic strong solution `w_i` of
`∂_t w_i − d_iΔw_i = w_i(m − w_0 − w_1)` (Neumann), `w_j ≥ 0`, satisfies `w_i ≤ B` on
`Ω̄ × [0, 1]` whenever `m ≤ B`, `B > 0`. Route: if `A = max w_i(·, 0) > B`, the spatially
constant function `A e^{−δt}` (`δ > 0` with `A e^{−δ} ≥ B + δ`) is a supersolution on `[0, 1]`
(scalar comparison `IsSrcSol.le_of_lin`), so `max w_i(·, 1) ≤ A e^{−δ} < A`, contradicting
periodicity; if `A ≤ B`, the constant `B` is a supersolution.

* `isSrcSol_exp`: `A e^{−δt}` in the source class;
* `le_of_periodic_comp`: the bound;
* `IsCoexPair.le_bound`: both components of a coexistence state are `≤ B`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.le_of_periodic_comp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.IsCoexPair.le_bound`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Comp ReactionDiffusionLib.LamLou.Internal.Ch02Param
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys2 ReactionDiffusionLib.LamLou.Internal.Ch02Sys
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {hN : 0 < N} {d : Fin 2 → ℝ} {σ : Fin 2 → ℝ} {m : E × ℝ → ℝ}

/-- **`A e^{−δt}` is in the source class** with source `−δ A e^{−δt}`. -/
theorem isSrcSol_exp (P : NeuSys hN Ω d) (i : Fin 2) (A δ : ℝ) :
    IsSrcSol Ω (constA N (d i)) ((fun _ => 0 : Fin 2 → E × ℝ → E) i) (ptOf (P.β i))
      (fun _ => 0) (p0Of (P.γ i)) 0 1 (fun X => -δ * (A * Real.exp (-δ * X.2)))
      (fun X => A * Real.exp (-δ * X.2)) := by
  have hψ := isObliqueStrongSolution_const_of_bounded (a := fun _ => (d i) •
    (1 : Matrix (Fin N) (Fin N) ℝ)) (b := 0) (p := fun x => -inwardUnitNormal Ω x)
    P.isBounded 1
  have hψ' : IsObliqueStrongSolution Ω (fun _ => (d i) • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun _ => 1) (fun x => 0 * 1) := by
    simpa using hψ
  have hw := Ch02Reg.isPeriodicParabolicStrongSolution_timeMul (c := fun _ => 0)
    (b := fun _ => 0) (g := fun _ => 1) P.isOpen P.isBounded
    (fun t => by simpa using hasDerivAt_const t (1 : ℝ)) continuous_const
    (fun X _ => by simp) rfl hψ'
  have h1 := isSrcSol_of_periodicStrong hw
  have h2 := isSrcSol_congr_bdry h1 (p' := ptOf (P.β i)) (p0' := p0Of (P.γ i)) fun X hX =>
    ⟨(P.heq i X ⟨hX.1, mem_univ _⟩).1.symm, (P.heq i X ⟨hX.1, mem_univ _⟩).2.symm⟩
  have hm : ContDiff ℝ ∞ (fun t : ℝ => A * Real.exp (-δ * t)) := by fun_prop
  have h3 := Ch02Sys.IsSrcSol.timeMul hm h2
  have hder : ∀ t : ℝ, deriv (fun t : ℝ => A * Real.exp (-δ * t)) t =
      -δ * (A * Real.exp (-δ * t)) := fun t => by
    have h : HasDerivAt (fun t : ℝ => A * Real.exp (-δ * t))
        (A * (Real.exp (-δ * t) * (-δ * 1))) t :=
      (((hasDerivAt_id t).const_mul (-δ)).exp).const_mul A
    rw [h.deriv]
    ring
  refine (h3.congr_src fun X _ => ?_).congr P.isOpen fun X _ => by simp
  rw [hder]
  simp

/-- **A priori bound** of a nonnegative periodic component: `w_i ≤ B` on `Ω̄ × [0, 1]`. -/
theorem le_of_periodic_comp (hΩ : IsSmoothConnectedDomain Ω) (P : NeuSys hN Ω d) (i : Fin 2)
    (hσ : σ i = 1)
    {w : Fin 2 → E × ℝ → ℝ} (hwc : ∀ j, ContinuousOn (w j) (closure Ω ×ˢ univ))
    (hwp : ∀ j x t, w j (x, t + 1) = w j (x, t))
    (hwn : ∀ j, ∀ X ∈ closure Ω ×ˢ univ, 0 ≤ w j X)
    (hs : IsPeriodicParabolicStrongSolution Ω 1 (constA N (d i)) 0
      (fun X => m X - w 0 X - w 1 X) (fun X => -inwardUnitNormal Ω X.1) 0 (w i) (fun _ => 0))
    {B : ℝ} (hB : 0 < B) (hmB : ∀ X ∈ closure Ω ×ˢ univ, m X ≤ B) :
    ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, w i X ≤ B := by
  have := P.compactSpace
  have hu := isSrcSol_comp_of_periodic P i hσ hs
  obtain ⟨C, -, hC⟩ := exists_abs_le_of_periodic P.isBounded (hwc i) (hwp i)
  have hXu : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, X ∈ closure Ω ×ˢ (univ : Set ℝ) := fun X hX =>
    ⟨subset_closure hX.1, mem_univ _⟩
  have hsrc : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, compSrc σ m i X (fun l => w l X) ≤
      (B - w i X) * w i X := fun X hX => by
    have h0 := hwn 0 X (hXu X hX)
    have h1 := hwn 1 X (hXu X hX)
    have hi := hwn i X (hXu X hX)
    have hm := hmB X (hXu X hX)
    simp only [compSrc, hσ, one_mul]
    fin_cases i
    · change w 0 X * (m X - w 0 X - w 1 X) ≤ (B - w 0 X) * w 0 X
      nlinarith
    · change w 1 X * (m X - w 0 X - w 1 X) ≤ (B - w 1 X) * w 1 X
      nlinarith
  -- the maximum of `w_i(·, 0)`
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hc0 : ContinuousOn (fun y => w i (y, 0)) (closure Ω) :=
    (hwc i).comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, mem_univ _⟩
  obtain ⟨y₀, hy₀, hmax⟩ := P.isCompact_closure.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hc0
  set A := w i (y₀, 0) with hA
  have hmax' : ∀ x ∈ closure Ω, w i (x, 0) ≤ A := fun x hx => hmax hx
  by_cases hAB : A ≤ B
  · intro X hX
    exact IsSrcSol.le_of_lin (P.hyp i) hu (κ := fun X => -w i X) (M := C) (r := B)
      (fun X hX => by rw [abs_neg]; exact hC X (hXu X hX))
      (fun X hX => by have := hsrc X hX; linarith) hB.le
      (fun x hx => (hmax' x hx).trans hAB) X.1 hX.1 X.2 hX.2
  · push Not at hAB
    exfalso
    have hA0 : 0 < A := hB.trans hAB
    obtain ⟨δ, hδA, hδ⟩ : ∃ δ : ℝ, 0 < A * Real.exp (-δ) - B - δ ∧ 0 < δ := by
      have hcont : Continuous (fun δ : ℝ => A * Real.exp (-δ) - B - δ) := by fun_prop
      have h0v : 0 < A * Real.exp (-0) - B - 0 := by simp; linarith
      have hev := hcont.continuousAt.eventually (lt_mem_nhds h0v)
      have hev' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < A * Real.exp (-δ) - B - δ :=
        hev.filter_mono nhdsWithin_le_nhds
      exact (hev'.and self_mem_nhdsWithin).exists
    have hy := isSrcSol_exp P i A δ
    have hv := hu.sub hy
    have hyb : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, B + δ ≤ A * Real.exp (-δ * X.2) ∧
        A * Real.exp (-δ * X.2) ≤ A := fun X hX => by
      have e1 : Real.exp (-δ) ≤ Real.exp (-δ * X.2) :=
        Real.exp_le_exp.2 (by nlinarith [hX.2.1, hX.2.2])
      have e2 : Real.exp (-δ * X.2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [hX.2.1])
      constructor
      · nlinarith
      · nlinarith
    have hle := IsSrcSol.le_of_lin (P.hyp i) hv
      (κ := fun X => -(w i X + A * Real.exp (-δ * X.2) - B)) (M := C + A + B) (r := 0)
      (fun X hX => by
        have h1 := hC X (hXu X hX)
        have h2 := hyb X hX
        have h3 := hwn i X (hXu X hX)
        rw [abs_le] at h1 ⊢
        constructor <;> nlinarith)
      (fun X hX => by
        have h1 := hsrc X hX
        have h2 := hyb X hX
        have h3 := hwn i X (hXu X hX)
        have h4 : 0 ≤ A * Real.exp (-δ * X.2) * (A * Real.exp (-δ * X.2) - B - δ) :=
          mul_nonneg (by positivity) (by linarith [h2.1])
        nlinarith)
      le_rfl (fun x hx => by
        simp only [mul_zero, Real.exp_zero, mul_one]
        linarith [hmax' x hx])
    have h1 := hle y₀ hy₀ 1 ⟨zero_le_one, le_rfl⟩
    have hper : w i (y₀, 1) = A := by
      have e := hwp i y₀ 0
      rw [zero_add] at e
      exact e
    simp only [mul_one] at h1
    rw [hper] at h1
    have : A * Real.exp (-δ) < A := by
      have : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      nlinarith
    linarith

/-- **Both components of a coexistence state are bounded by `B ≥ m`, `B > 0`.** -/
theorem IsCoexPair.le_bound (hN1 : 1 ≤ N) (hΩ : IsSmoothConnectedDomain Ω) {d₁ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) {U V : E × ℝ → ℝ} (h : IsCoexPair Ω d₁ d₂ m U V) {B : ℝ}
    (hB : 0 < B) (hmB : ∀ X ∈ closure Ω ×ˢ univ, m X ≤ B) :
    ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, U X ≤ B ∧ V X ≤ B := by
  obtain ⟨cU, cV, pU, pV, nU, nV, -, -, sU, sV⟩ := h
  have hd' : ∀ i, 0 < (![d₁, d₂] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · exact hd₁
    · exact hd₂
  obtain ⟨P⟩ := exists_neuSys hN1 hΩ hd'
  have hwc : ∀ j, ContinuousOn ((![U, V] : Fin 2 → E × ℝ → ℝ) j) (closure Ω ×ˢ univ) :=
    fun j => by fin_cases j <;> assumption
  have hwp : ∀ j x t, (![U, V] : Fin 2 → E × ℝ → ℝ) j (x, t + 1) =
      (![U, V] : Fin 2 → E × ℝ → ℝ) j (x, t) := fun j x t => by
    fin_cases j
    · exact pU x t
    · exact pV x t
  have hwn : ∀ j, ∀ X ∈ closure Ω ×ˢ univ, 0 ≤ (![U, V] : Fin 2 → E × ℝ → ℝ) j X :=
    fun j X hX => by
      fin_cases j
      · exact nU X hX
      · exact nV X hX
  intro X hX
  exact ⟨le_of_periodic_comp (σ := fun _ => 1) hΩ P 0 rfl hwc hwp hwn sU hB hmB X hX,
    le_of_periodic_comp (σ := fun _ => 1) hΩ P 1 rfl hwc hwp hwn sV hB hmB X hX⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
