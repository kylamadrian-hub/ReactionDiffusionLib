/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch03.IsPeriodicParabolicSystemEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch03Comp.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.WMPMain
import ReactionDiffusionLib.LamLou.Ch03.Thm3_2_1
import ReactionDiffusionLib.LamLou.Ch03.Thm3_2_2

/-!
# Principal eigenvalues of competitive periodic-parabolic systems of two equations (internal)

Lam–Lou, Theorems 3.3.2 and 3.3.3 (p. 69): "By the transformation `(φ₁, φ₂) = (φ, −ψ)`, the
following results are special cases of Theorem 3.2.1 and 3.2.2." Here the flip is
`(φ, ψ) ↦ (−φ, ψ)` (eigenfunctions with `φ ≤ 0 ≤ ψ`, as in the statements), with the
coupling matrix `flipC C` (off-diagonal entries negated); eigenvalues of the competitive system
are eigenvalues of the cooperative one (`sysEig_flip`). For Theorem 3.3.3 the pointwise
`max (c₁₂, c₂₁) < 0` on the compact `Ω̄ × [0, T]` gives the uniform bound required by
Theorem 3.2.2.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Comp.thm_3_3_2`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Comp.thm_3_3_3`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Comp

open Set Filter Topology ReactionDiffusionLib.LamLou

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The negative of a strong solution of `u_t + L u = f` solves `v_t + L v = −f`. -/
theorem strongSol_neg {q : ℝ} {Q : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c f u : E × ℝ → ℝ} (h : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSolution q Q a b c (fun X => -f X) (fun X => -u X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  have hW' := Ch01KS.isW21pSobolev_const_mul (-1) hW
  refine ⟨fun X => -1 * ut X, fun i X => -1 * ux i X, fun i j X => -1 * uxx i j X, ?_, ?_⟩
  · have e : (fun X => ((-u X : ℝ) : ℂ)) = fun X => ((-1 * u X : ℝ) : ℂ) := by
      funext X; simp
    rw [e]; exact hW'
  · filter_upwards [heq] with X hX
    rw [← hX]
    simp only [mul_neg, neg_mul, one_mul, Finset.sum_neg_distrib]
    ring

/-- The negative of a classical boundary subsolution (with `g = 0`) is a supersolution. -/
theorem boundarySuper_neg {Ω : Set E} {I J : Set ℝ} {p : E × ℝ → E} {p0 u : E × ℝ → ℝ}
    (h : IsParabolicClassicalBoundarySubsolution Ω I J p p0 (fun _ => 0) u) :
    IsParabolicClassicalBoundarySupersolution Ω I J p p0 (fun _ => 0) (fun X => -u X) := by
  obtain ⟨hc, Du, hDc, hDd, hBi⟩ := h
  refine ⟨hc.neg, fun X => -Du X, hDc.neg, fun X hX => (hDd X hX).neg, fun X hX => ?_⟩
  have := hBi X hX
  change (0 : ℝ) ≤ -(Du X (p X)) + p0 X * -u X
  linarith

/-- The negative of a periodic strong solution of `u_t + L u = f` solves `v_t + L v = −f`. -/
theorem periodicSol_neg {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c p0 u f : E × ℝ → ℝ}
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f) :
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 (fun X => -u X) (fun X => -f X) :=
  ⟨fun q hq => strongSol_neg (h.1 q hq), Ch01Huska.boundarySub_neg h.2.2.1,
    boundarySuper_neg h.2.1, fun x hx => by simp only [h.2.2.2 x hx]⟩

/-- Change of the right side by a pointwise equal one. -/
theorem periodicSol_congr {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c p0 u f g : E × ℝ → ℝ}
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f) (e : ∀ X, f X = g X) :
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 u g := by
  have : f = g := funext e
  exact this ▸ h

/-- The flip `(w₀, w₁) ↦ (−w₀, w₁)`. -/
@[expose] def flipW (w : Fin 2 → E × ℝ → ℝ) : Fin 2 → E × ℝ → ℝ :=
  ![fun X => -w 0 X, w 1]

/-- Eigenvalues of the competitive system are eigenvalues of the flipped cooperative system. -/
theorem sysEig_flip {Ω : Set E} {T : ℝ} {a : Fin 2 → E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → E × ℝ → E} {p0 : Fin 2 → E × ℝ → ℝ} {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {μ : ℂ} (h : IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ) :
    IsPeriodicParabolicSystemEigenvalue Ω T a b (flipC C) p p0 μ := by
  obtain ⟨u, v, hne, hk⟩ := h
  refine ⟨flipW u, flipW v, ?_, fun k => ?_⟩
  · obtain ⟨k, X, hX, h⟩ := hne
    refine ⟨k, X, hX, ?_⟩
    fin_cases k
    · simpa [flipW] using h
    · simpa [flipW] using h
  · fin_cases k
    · exact ⟨periodicSol_congr (periodicSol_neg (hk 0).1) fun X => by
          simp [flipW, flipC, Fin.sum_univ_two]; ring,
        periodicSol_congr (periodicSol_neg (hk 0).2) fun X => by
          simp [flipW, flipC, Fin.sum_univ_two]; ring⟩
    · exact ⟨periodicSol_congr (hk 1).1 fun X => by
          simp [flipW, flipC, Fin.sum_univ_two],
        periodicSol_congr (hk 1).2 fun X => by
          simp [flipW, flipC, Fin.sum_univ_two]⟩

theorem flipC_periodic {Ω : Set E} {T : ℝ} {a : Fin 2 → E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : Fin 2 → E × ℝ → E} {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t)) :
    ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        flipC C (x, t + T) = flipC C (x, t) := fun x hx t =>
  ⟨(hper x hx t).1, by simp only [flipC, (hper x hx t).2]⟩

/-- **Lam–Lou, Theorem 3.3.2** (internal form of `lamlou_thm_3_3_2`). -/
theorem thm_3_3_2 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hcomp : ∀ X ∈ Ω ×ˢ Set.Ioc 0 T, C X 0 1 ≤ 0 ∧ C X 1 0 ≤ 0) :
    ∃ lam1 : ℝ,
      (∃ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≠ 0 ∨ ψ X ≠ 0) ∧
        (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ X ≤ 0 ∧ 0 ≤ ψ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X)) ∧
      ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ → lam1 ≤ μ.re :=
  by
  obtain ⟨lam1, ⟨Φ, hne, hnn, hsol⟩, hmin⟩ := lamlou_thm_3_2_1 (K := 2) (C := flipC C)
    (by norm_num) hset (continuousOn_flipC hC) (flipC_periodic hper) hpper hp (flipC_coop hcomp)
  refine ⟨lam1, ⟨fun X => -Φ 0 X, Φ 1, ?_, fun X hX => ⟨neg_nonpos.2 (hnn 0 X hX), hnn 1 X hX⟩,
    ?_, ?_⟩, fun μ hμ => hmin μ (sysEig_flip hμ)⟩
  · obtain ⟨k, X, hX, h⟩ := hne
    fin_cases k
    · exact ⟨X, hX, Or.inl (neg_ne_zero.2 h)⟩
    · exact ⟨X, hX, Or.inr h⟩
  · exact periodicSol_congr (periodicSol_neg (hsol 0)) fun X => by
      simp [flipC, Fin.sum_univ_two]; ring
  · exact periodicSol_congr (hsol 1) fun X => by
      simp [flipC, Fin.sum_univ_two]

/-- Nonnegativity on `Ω × (0, T]` extends to `Ω̄ × [0, T]` for continuous functions. -/
theorem nonneg_closure {Ω : Set E} {T : ℝ} (hT : 0 < T) {g : E × ℝ → ℝ}
    (hg : ContinuousOn g (closure Ω ×ˢ Icc 0 T)) (h : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ g X) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ g X := by
  have hcl : closure (Ω ×ˢ Ioc 0 T) = closure Ω ×ˢ Icc 0 T := by
    rw [closure_prod_eq, closure_Ioc hT.ne]
  intro X hX
  rw [← hcl] at hX hg
  exact le_on_closure h continuousOn_const hg hX

/-- A uniform negative bound for the off-diagonal entries from the pointwise one on the compact
`Ω̄ × [0, T]`. -/
theorem exists_uniform_coop {Ω : Set E} (hΩ : TauCeti.PDE.IsSmoothConnectedDomain Ω) {T : ℝ}
    (hT : 0 < T) {C : E × ℝ → Matrix (Fin 2) (Fin 2) ℝ} (hC : ContinuousOn C (closure Ω ×ˢ Icc 0 T))
    (hneg : ∀ X ∈ closure Ω ×ˢ Icc 0 T, max (C X 0 1) (C X 1 0) < 0) :
    ∀ k l : Fin 2, k ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ X ∈ Ω ×ˢ Ioc 0 T, ε ≤ flipC C X k l := by
  have hK : IsCompact (closure Ω ×ˢ Icc 0 T) :=
    hΩ.isBounded.isCompact_closure.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hne : (closure Ω ×ˢ Icc 0 T).Nonempty := ⟨(x₀, 0), subset_closure hx₀, le_rfl, hT.le⟩
  have hent : ∀ i j : Fin 2, ContinuousOn (fun X => C X i j) (closure Ω ×ˢ Icc 0 T) :=
    fun i j => (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hC)
  obtain ⟨X₀, hX₀, hmax⟩ := hK.exists_isMaxOn hne ((hent 0 1).sup (hent 1 0))
  have hm := hneg X₀ hX₀
  have hle : ∀ X ∈ Ω ×ˢ Ioc 0 T, max (C X 0 1) (C X 1 0) ≤ max (C X₀ 0 1) (C X₀ 1 0) :=
    fun X hX => isMaxOn_iff.1 hmax X ⟨subset_closure hX.1, hX.2.1.le, hX.2.2⟩
  intro k l hkl
  refine ⟨-max (C X₀ 0 1) (C X₀ 1 0), by linarith, fun X hX => ?_⟩
  have h1 := hle X hX
  fin_cases k <;> fin_cases l
  · exact absurd rfl hkl
  · simp only [flipC, Fin.zero_eta, Fin.isValue, Fin.mk_one, Matrix.of_apply, zero_ne_one,
      ite_false, neg_mul, one_mul, neg_le_neg_iff]
    exact (le_max_left _ _).trans h1
  · simp only [flipC, Fin.mk_one, Fin.isValue, Fin.zero_eta, Matrix.of_apply, one_ne_zero,
      ite_false, neg_mul, one_mul, neg_le_neg_iff]
    exact (le_max_right _ _).trans h1
  · exact absurd rfl hkl

/-- **Lam–Lou, Theorem 3.3.3** (internal form of `lamlou_thm_3_3_3`). -/
theorem thm_3_3_3 {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω ×ˢ Set.Icc 0 T))
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      (∀ k, a k (x, t + T) = a k (x, t) ∧ b k (x, t + T) = b k (x, t)) ∧
        C (x, t + T) = C (x, t))
    (hpper : ∀ k, ∀ x ∈ frontier Ω, ∀ t : ℝ,
      p k (x, t + T) = p k (x, t) ∧ p0 k (x, t + T) = p0 k (x, t))
    (hp : ∀ k, ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p k (x, t) - p k (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 k (x, t) - p0 k (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    (hneg : ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, max (C X 0 1) (C X 1 0) < 0) :
    ∃ lam1 : ℝ, ∃ φ1 ψ1 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      (IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ1
        (fun X => C X 0 0 * φ1 X + C X 0 1 * ψ1 X + lam1 * φ1 X) ∧
      IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ1
        (fun X => C X 1 0 * φ1 X + C X 1 1 * ψ1 X + lam1 * ψ1 X)) ∧
      (∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ1 X < 0 ∧ 0 < ψ1 X) ∧
      (∀ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X) →
        ∃ r : ℝ, ∀ X ∈ closure Ω ×ˢ Set.Icc 0 T, φ X = r * φ1 X ∧ ψ X = r * ψ1 X) ∧
      (¬ ∃ φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X + φ1 X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X + ψ1 X)) ∧
      (∃ δ : ℝ, 0 < δ ∧ ∀ μ : ℂ, IsPeriodicParabolicSystemEigenvalue Ω T a b C p p0 μ →
        (∀ n : ℤ, μ ≠ ⟨lam1, 2 * Real.pi * n / T⟩) → lam1 + δ ≤ μ.re) ∧
      ∀ (μ : ℝ) (φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
        IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
          (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + μ * φ X) ∧
        IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
          (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + μ * ψ X) →
        (∃ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≠ 0 ∨ ψ X ≠ 0) →
        (∀ X ∈ Ω ×ˢ Set.Ioc 0 T, φ X ≤ 0 ∧ 0 ≤ ψ X) → μ = lam1 :=
  by
  have hT : 0 < T := (hset 0).1.2.1
  obtain ⟨lam1, Φ, hsol, hpos, hgeo, halg, hgap, hit4⟩ := lamlou_thm_3_2_2 (K := 2)
    (C := flipC C) (by norm_num) hset (continuousOn_flipC hC) (flipC_periodic hper) hpper hp
    (exists_uniform_coop (hset 0).1.1 hT hC hneg)
  have hsol' : ∀ φ ψ : E × ℝ → ℝ, ∀ μ : ℝ, ∀ g₀ g₁ : E × ℝ → ℝ,
      IsPeriodicParabolicStrongSolution Ω T (a 0) (b 0) (fun _ => 0) (p 0) (p0 0) φ
        (fun X => C X 0 0 * φ X + C X 0 1 * ψ X + μ * φ X + g₀ X) →
      IsPeriodicParabolicStrongSolution Ω T (a 1) (b 1) (fun _ => 0) (p 1) (p0 1) ψ
        (fun X => C X 1 0 * φ X + C X 1 1 * ψ X + μ * ψ X + g₁ X) →
      ∀ k, IsPeriodicParabolicStrongSolution Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k)
        (![fun X => -φ X, ψ] k)
        (fun X => ∑ l, flipC C X k l * ![fun X => -φ X, ψ] l X + μ * ![fun X => -φ X, ψ] k X +
          ![fun X => -g₀ X, g₁] k X) := by
    intro φ ψ μ g₀ g₁ h0 h1 k
    fin_cases k
    · exact periodicSol_congr (periodicSol_neg h0) fun X => by
        simp [flipC, Fin.sum_univ_two]; ring
    · exact periodicSol_congr h1 fun X => by
        simp [flipC, Fin.sum_univ_two]
  refine ⟨lam1, fun X => -Φ 0 X, Φ 1, ⟨?_, ?_⟩, fun X hX => ⟨neg_neg_iff_pos.2 (hpos 0 X hX),
    hpos 1 X hX⟩, ?_, ?_, ?_, ?_⟩
  · exact periodicSol_congr (periodicSol_neg (hsol 0)) fun X => by
      simp [flipC, Fin.sum_univ_two]; ring
  · exact periodicSol_congr (hsol 1) fun X => by
      simp [flipC, Fin.sum_univ_two]
  · rintro φ ψ ⟨h0, h1⟩
    have h0' := periodicSol_congr h0 (g := fun X => C X 0 0 * φ X + C X 0 1 * ψ X + lam1 * φ X +
      (fun _ => (0 : ℝ)) X) fun X => by ring
    have h1' := periodicSol_congr h1 (g := fun X => C X 1 0 * φ X + C X 1 1 * ψ X + lam1 * ψ X +
      (fun _ => (0 : ℝ)) X) fun X => by ring
    obtain ⟨r, hr⟩ := hgeo _ fun k => periodicSol_congr (hsol' φ ψ lam1 _ _ h0' h1' k)
      fun X => by fin_cases k <;> simp
    refine ⟨r, fun X hX => ⟨?_, ?_⟩⟩
    · have := hr 0 X hX
      simp only [Matrix.cons_val_zero] at this
      rw [mul_neg]; linarith
    · simpa using hr 1 X hX
  · rintro ⟨φ, ψ, h0, h1⟩
    refine halg ⟨_, fun k => periodicSol_congr (hsol' φ ψ lam1 _ _ h0 h1 k) fun X => ?_⟩
    fin_cases k <;> simp
  · obtain ⟨δ, hδ, h⟩ := hgap
    exact ⟨δ, hδ, fun μ hμ hne => h μ (sysEig_flip hμ) hne⟩
  · rintro μ φ ψ ⟨h0, h1⟩ hne hsign
    have h0' := periodicSol_congr h0 (g := fun X => C X 0 0 * φ X + C X 0 1 * ψ X + μ * φ X +
      (fun _ => (0 : ℝ)) X) fun X => by ring
    have h1' := periodicSol_congr h1 (g := fun X => C X 1 0 * φ X + C X 1 1 * ψ X + μ * ψ X +
      (fun _ => (0 : ℝ)) X) fun X => by ring
    refine hit4 μ _ (fun k => periodicSol_congr (hsol' φ ψ μ _ _ h0' h1' k)
      fun X => by fin_cases k <;> simp) (fun k => ?_) ?_
    · fin_cases k
      · exact nonneg_closure hT h0.2.1.1.neg fun X hX => neg_nonneg.2 (hsign X hX).1
      · exact nonneg_closure hT h1.2.1.1 fun X hX => (hsign X hX).2
    · obtain ⟨X, hX, h | h⟩ := hne
      · exact ⟨0, X, hX, by simpa using h⟩
      · exact ⟨1, X, hX, by simpa using h⟩

end ReactionDiffusionLib.LamLou.Internal.Ch03Comp

end
