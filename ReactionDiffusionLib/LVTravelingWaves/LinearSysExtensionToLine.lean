/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.LinearODEGlobalExistence

/-!
# Extension of a half-line solution of a linear system to `ℝ`

The system

    P'' + c₁ P' + a₁₁ P + a₁₂ Q = g₁,
    d Q'' + c₂ Q' + a₂₂ Q + a₂₁ P = g₂

with continuous coefficients is written as `Y' = A(ξ) Y + b(ξ)` for `Y = ((P, P'), (Q, Q'))`.
A solution on `[X, ∞)` extends to a solution on `ℝ` that agrees with it on `(X, ∞)`
(`exists_extension_linearSys`), by global existence and uniqueness for linear systems.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set

/-- The phase space `((P, P'), (Q, Q'))`. -/
abbrev PhaseSpace4 := (ℝ × ℝ) × (ℝ × ℝ)

/-- Coordinates. -/
@[expose] noncomputable def phaseP : PhaseSpace4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
@[expose] noncomputable def phaseP' : PhaseSpace4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))
@[expose] noncomputable def phaseQ : PhaseSpace4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
@[expose] noncomputable def phaseQ' : PhaseSpace4 →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))

/-- Assemble four coordinate functionals. -/
@[expose] noncomputable def phaseMk
    (a b c e : PhaseSpace4 →L[ℝ] ℝ) : PhaseSpace4 →L[ℝ] PhaseSpace4 := (a.prod b).prod (c.prod e)

private theorem mk4_apply (a b c e : PhaseSpace4 →L[ℝ] ℝ) (Y : PhaseSpace4) :
    phaseMk a b c e Y = ((a Y, b Y), (c Y, e Y)) := rfl

/-- The matrix of the system. -/
@[expose] noncomputable def linSysMat (c₁ c₂ d : ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → ℝ)
    (ξ : ℝ) : PhaseSpace4 →L[ℝ] PhaseSpace4 :=
  phaseMk phaseP' ((-c₁) • phaseP') phaseQ' ((-c₂ / d) • phaseQ') +
    a₁₁ ξ • phaseMk 0 (-phaseP) 0 0 + a₁₂ ξ • phaseMk 0 (-phaseQ) 0 0 +
    a₂₂ ξ • phaseMk 0 0 0 ((-1 / d) • phaseQ) + a₂₁ ξ • phaseMk 0 0 0 ((-1 / d) • phaseP)

private theorem sysMat_apply (c₁ c₂ d : ℝ) (a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → ℝ) (ξ y₁ y₂ y₃ y₄ : ℝ) :
    linSysMat c₁ c₂ d a₁₁ a₁₂ a₂₁ a₂₂ ξ ((y₁, y₂), (y₃, y₄)) =
      ((y₂, -c₁ * y₂ - a₁₁ ξ * y₁ - a₁₂ ξ * y₃),
        (y₄, (-c₂ * y₄ - a₂₂ ξ * y₃ - a₂₁ ξ * y₁) / d)) := by
  simp [linSysMat, mk4_apply, phaseP, phaseP', phaseQ, phaseQ']
  constructor <;> ring

private theorem continuous_sysMat (c₁ c₂ d : ℝ) {a₁₁ a₁₂ a₂₁ a₂₂ : ℝ → ℝ} (h₁₁ : Continuous a₁₁)
    (h₁₂ : Continuous a₁₂) (h₂₁ : Continuous a₂₁) (h₂₂ : Continuous a₂₂) :
    Continuous (linSysMat c₁ c₂ d a₁₁ a₁₂ a₂₁ a₂₂) := by
  unfold linSysMat
  fun_prop

/-- **Extension.** A solution on `[X, ∞)` extends to `ℝ`. -/
theorem exists_extension_linearSys {c₁ c₂ d X : ℝ} {a₁₁ a₁₂ a₂₁ a₂₂ g₁ g₂ : ℝ → ℝ} (hd : d ≠ 0)
    (h₁₁ : Continuous a₁₁) (h₁₂ : Continuous a₁₂) (h₂₁ : Continuous a₂₁)
    (h₂₂ : Continuous a₂₂) (hg₁ : Continuous g₁) (hg₂ : Continuous g₂)
    {p p₁ p₂ q q₁ q₂ : ℝ → ℝ}
    (hp : ∀ ξ, HasDerivAt p (p₁ ξ) ξ) (hp₁ : ∀ ξ, HasDerivAt p₁ (p₂ ξ) ξ)
    (hq : ∀ ξ, HasDerivAt q (q₁ ξ) ξ) (hq₁ : ∀ ξ, HasDerivAt q₁ (q₂ ξ) ξ)
    (ep : ∀ ξ, X ≤ ξ → p₂ ξ + c₁ * p₁ ξ + a₁₁ ξ * p ξ + a₁₂ ξ * q ξ = g₁ ξ)
    (eq : ∀ ξ, X ≤ ξ → d * q₂ ξ + c₂ * q₁ ξ + a₂₂ ξ * q ξ + a₂₁ ξ * p ξ = g₂ ξ) :
    ∃ P P₁ P₂ Q Q₁ Q₂ : ℝ → ℝ,
      (∀ ξ, HasDerivAt P (P₁ ξ) ξ) ∧ (∀ ξ, HasDerivAt P₁ (P₂ ξ) ξ) ∧ Continuous P₂ ∧
      (∀ ξ, HasDerivAt Q (Q₁ ξ) ξ) ∧ (∀ ξ, HasDerivAt Q₁ (Q₂ ξ) ξ) ∧ Continuous Q₂ ∧
      (∀ ξ, P₂ ξ + c₁ * P₁ ξ + a₁₁ ξ * P ξ + a₁₂ ξ * Q ξ = g₁ ξ) ∧
      (∀ ξ, d * Q₂ ξ + c₂ * Q₁ ξ + a₂₂ ξ * Q ξ + a₂₁ ξ * P ξ = g₂ ξ) ∧
      (∀ ξ, X < ξ → P ξ = p ξ ∧ P₁ ξ = p₁ ξ ∧ Q ξ = q ξ ∧ Q₁ ξ = q₁ ξ) := by
  set A := linSysMat c₁ c₂ d a₁₁ a₁₂ a₂₁ a₂₂
  set b : ℝ → PhaseSpace4 := fun ξ => ((0, g₁ ξ), (0, g₂ ξ / d))
  have hA : Continuous A := continuous_sysMat c₁ c₂ d h₁₁ h₁₂ h₂₁ h₂₂
  have hb : Continuous b := by fun_prop
  set t₀ := X + 1
  obtain ⟨x, hx0, hx⟩ := linear_exists hA hb t₀ ((p t₀, p₁ t₀), (q t₀, q₁ t₀))
  set P : ℝ → ℝ := fun ξ => (x ξ).1.1
  set P₁ : ℝ → ℝ := fun ξ => (x ξ).1.2
  set Q : ℝ → ℝ := fun ξ => (x ξ).2.1
  set Q₁ : ℝ → ℝ := fun ξ => (x ξ).2.2
  have hxe : ∀ ξ, x ξ = ((P ξ, P₁ ξ), (Q ξ, Q₁ ξ)) := fun ξ => rfl
  set P₂ : ℝ → ℝ := fun ξ => -c₁ * P₁ ξ - a₁₁ ξ * P ξ - a₁₂ ξ * Q ξ + g₁ ξ
  set Q₂ : ℝ → ℝ := fun ξ => (-c₂ * Q₁ ξ - a₂₂ ξ * Q ξ - a₂₁ ξ * P ξ) / d + g₂ ξ / d
  have hder : ∀ ξ, HasDerivAt x (((P₁ ξ, P₂ ξ), (Q₁ ξ, Q₂ ξ))) ξ := by
    intro ξ
    have := hx ξ
    rw [hxe ξ, sysMat_apply] at this
    convert this using 1
    ext <;> simp [P₂, Q₂, b]
  have hcx : Continuous x := continuous_iff_continuousAt.2 fun ξ => (hx ξ).continuousAt
  have cP : Continuous P := continuous_fst.comp (continuous_fst.comp hcx)
  have cP₁ : Continuous P₁ := continuous_snd.comp (continuous_fst.comp hcx)
  have cQ : Continuous Q := continuous_fst.comp (continuous_snd.comp hcx)
  have cQ₁ : Continuous Q₁ := continuous_snd.comp (continuous_snd.comp hcx)
  refine ⟨P, P₁, P₂, Q, Q₁, Q₂, fun ξ => (hder ξ).fst.fst, fun ξ => (hder ξ).fst.snd,
    by fun_prop, fun ξ => (hder ξ).snd.fst, fun ξ => (hder ξ).snd.snd, by fun_prop,
    fun ξ => by simp only [P₂]; ring, fun ξ => by simp only [Q₂]; field_simp; ring, ?_⟩
  -- agreement on `(X, ∞)`
  set y : ℝ → PhaseSpace4 := fun ξ => ((p ξ, p₁ ξ), (q ξ, q₁ ξ))
  have hy : ∀ ξ, X ≤ ξ → HasDerivAt y (A ξ (y ξ) + b ξ) ξ := by
    intro ξ hξ
    have h : HasDerivAt (fun x => ((p x, p₁ x), (q x, q₁ x)))
        ((p₁ ξ, p₂ ξ), (q₁ ξ, q₂ ξ)) ξ :=
      ((hp ξ).prodMk (hp₁ ξ)).prodMk ((hq ξ).prodMk (hq₁ ξ))
    refine h.congr_deriv ?_
    have e1 := ep ξ hξ
    have e2 := eq ξ hξ
    simp only [y, A, b, sysMat_apply, Prod.mk_add_mk]
    refine Prod.ext (Prod.ext (by simp) (by simp; linarith))
      (Prod.ext (by simp) (by simp; field_simp; linarith))
  intro ξ hξ
  have hmem : ∀ N : ℝ, ξ + 1 ≤ N → t₀ ∈ Ioo X N ∧ ξ ∈ Ioo X N := fun N hN => by
    refine ⟨⟨by simp [t₀], ?_⟩, ⟨hξ, by linarith⟩⟩
    simp only [t₀]; linarith
  set N := max (ξ + 1) (X + 2)
  have hN : ξ + 1 ≤ N := le_max_left _ _
  have hN2 : X + 2 ≤ N := le_max_right _ _
  have ht₀ : t₀ ∈ Ioo X N := ⟨by simp [t₀], by simp only [t₀]; linarith⟩
  have hEq := linear_unique_Ioo hA hb ht₀ (fun t _ => hx t)
    (fun t ht => hy t (le_of_lt ht.1)) (by rw [hx0])
  have := hEq ⟨hξ, by linarith⟩
  simp only [y] at this
  rw [hxe ξ] at this
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.1, this.1.2, this.2.1, this.2.2⟩

end ReactionDiffusionLib.LV
