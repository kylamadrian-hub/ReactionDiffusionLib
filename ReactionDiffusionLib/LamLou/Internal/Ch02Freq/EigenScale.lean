/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.TimeScale

/-!
# The periodic principal eigenvalue under a time dilation (internal)

For `κ > 0` and `κ T' = T`: if `λ₁` is the principal eigenvalue
(`IsPeriodicParabolicPrincipalEigenvalue`, items 1–4) of the problem with period `T` and
coefficients `a, b, c, p, p⁰`, then `κ λ₁` is the principal eigenvalue of the problem with
period `T'` and coefficients `κ a ∘ e, κ b ∘ e, κ c ∘ e, p ∘ e, p⁰ ∘ e`, `e(x, s) = (x, κ s)`
(`principal_tscale`). Every item is moved by `isPeriodicStrong_tscale`, forward with `κ` and back
with `κ⁻¹`; algebraic simplicity uses the factor `m = κ`; the gap `δ` becomes `κ δ`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Freq

open MeasureTheory Set

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem pt_inv {κ : ℝ} (hκ : κ ≠ 0) (X : E × ℝ) : ((X.1, κ * (κ⁻¹ * X.2)) : E × ℝ) = X := by
  rw [mul_inv_cancel_left₀ hκ]

theorem pt_inv' {κ : ℝ} (hκ : κ ≠ 0) (X : E × ℝ) : ((X.1, κ⁻¹ * (κ * X.2)) : E × ℝ) = X := by
  rw [inv_mul_cancel_left₀ hκ]

/-- Inverting the coefficient relations of a time dilation. -/
theorem coeff_inv {M : Type*} [AddCommGroup M] [Module ℝ M] {κ : ℝ} (hκ : κ ≠ 0)
    {g g' : E × ℝ → M} (hg : ∀ X, g' X = κ • g (X.1, κ * X.2)) (X : E × ℝ) :
    g X = κ⁻¹ • g' (X.1, κ⁻¹ * X.2) := by
  rw [hg]
  dsimp only
  rw [pt_inv hκ, smul_smul, inv_mul_cancel₀ hκ, one_smul]

theorem fun_inv {M : Type*} {κ : ℝ} (hκ : κ ≠ 0) {g g' : E × ℝ → M}
    (hg : ∀ X, g' X = g (X.1, κ * X.2)) (X : E × ℝ) : g X = g' (X.1, κ⁻¹ * X.2) := by
  rw [hg]
  dsimp only
  rw [pt_inv hκ]

/-- **The periodic principal eigenvalue under a time dilation.** -/
theorem principal_tscale {Ω : Set E} (hΩ : IsOpen Ω) {κ : ℝ} (hκ : 0 < κ) {T T' : ℝ}
    (hT : κ * T' = T)
    {a a' : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b b' p p' : E × ℝ → E} {c c' p0 p0' : E × ℝ → ℝ}
    (ha : ∀ X, a' X = κ • a (X.1, κ * X.2)) (hb : ∀ X, b' X = κ • b (X.1, κ * X.2))
    (hc : ∀ X, c' X = κ * c (X.1, κ * X.2)) (hp : ∀ X, p' X = p (X.1, κ * X.2))
    (hp0 : ∀ X, p0' X = p0 (X.1, κ * X.2)) {lam : ℝ}
    (h : IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam) :
    IsPeriodicParabolicPrincipalEigenvalue Ω T' a' b' c' p' p0' (κ * lam) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hκi : 0 < κ⁻¹ := inv_pos.2 hκ
  have hTi : κ⁻¹ * T = T' := by rw [← hT, inv_mul_cancel_left₀ hκ0]
  have hai : ∀ X, a X = κ⁻¹ • a' (X.1, κ⁻¹ * X.2) := coeff_inv hκ0 ha
  have hbi : ∀ X, b X = κ⁻¹ • b' (X.1, κ⁻¹ * X.2) := coeff_inv hκ0 hb
  have hci : ∀ X, c X = κ⁻¹ * c' (X.1, κ⁻¹ * X.2) := coeff_inv hκ0 hc
  have hpi : ∀ X, p X = p' (X.1, κ⁻¹ * X.2) := fun_inv hκ0 hp
  have hp0i : ∀ X, p0 X = p0' (X.1, κ⁻¹ * X.2) := fun_inv hκ0 hp0
  -- pulling back a periodic strong solution of the dilated problem
  have back : ∀ (m : ℝ) (v g u f : E × ℝ → ℝ),
      IsPeriodicParabolicStrongSolution Ω T' a' b' c' p' p0' v g →
      (∀ X, u X = m * v (X.1, κ⁻¹ * X.2)) → (∀ X, f X = m * (κ⁻¹ * g (X.1, κ⁻¹ * X.2))) →
      IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f :=
    fun m v g u f hv hu hf => isPeriodicStrong_tscale hΩ hκi m hTi hv hai hbi hci hpi hp0i hu hf
  have hmapi : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ((X.1, κ⁻¹ * X.2) : E × ℝ) ∈ closure Ω ×ˢ Icc 0 T' :=
    fun X hX => mapsTo_tscale_Icc Ω hκi hTi hX
  have hmap : ∀ X ∈ closure Ω ×ˢ Icc 0 T', ((X.1, κ * X.2) : E × ℝ) ∈ closure Ω ×ˢ Icc 0 T :=
    fun X hX => mapsTo_tscale_Icc Ω hκ hT hX
  have hmapo : ∀ X ∈ Ω ×ˢ Ioc 0 T', ((X.1, κ * X.2) : E × ℝ) ∈ Ω ×ˢ Ioc 0 T :=
    fun X hX => ⟨hX.1, (mem_Ioc_iff_mul hκ hT X.2).2 hX.2⟩
  obtain ⟨φ1, hφ1, hpos, hgeo, halg, ⟨δ, hδ, hgap⟩, h4⟩ := h
  set φ1' : E × ℝ → ℝ := fun X => φ1 (X.1, κ * X.2) with hφ1'
  refine ⟨φ1', isPeriodicStrong_tscale hΩ hκ 1 hT hφ1 ha hb hc hp hp0 (fun X => by simp [hφ1'])
    (fun X => by simp only [hφ1']; ring), fun X hX => hpos _ (hmap X hX), ?_, ?_, ?_, ?_⟩
  · -- geometric simplicity
    intro φ hφ
    obtain ⟨k, hk⟩ := hgeo (fun X => φ (X.1, κ⁻¹ * X.2))
      (back 1 φ _ _ _ hφ (fun X => by ring) (fun X => by field_simp))
    refine ⟨k, fun X hX => ?_⟩
    have h1 := hk _ (hmap X hX)
    simp only [pt_inv' hκ0] at h1
    exact h1
  · -- algebraic simplicity
    rintro ⟨ψ, hψ⟩
    refine halg ⟨fun X => κ * ψ (X.1, κ⁻¹ * X.2), back κ ψ _ _ _ hψ (fun X => rfl)
      (fun X => ?_)⟩
    simp only [hφ1', pt_inv hκ0]
    field_simp
  · -- the gap
    refine ⟨κ * δ, mul_pos hκ hδ, fun μ hμ hne => ?_⟩
    obtain ⟨u, v, ⟨X, hX, hX0⟩, hu, hv⟩ := hμ
    set ν : ℂ := ⟨κ⁻¹ * μ.re, κ⁻¹ * μ.im⟩ with hν
    have hν' : IsPeriodicParabolicEigenvalue Ω T a b c p p0 ν := by
      refine ⟨fun X => u (X.1, κ⁻¹ * X.2), fun X => v (X.1, κ⁻¹ * X.2),
        ⟨(X.1, κ * X.2), hmapo X hX, by simpa only [pt_inv' hκ0] using hX0⟩,
        back 1 u _ _ _ hu (fun X => by ring) (fun X => ?_),
        back 1 v _ _ _ hv (fun X => by ring) (fun X => ?_)⟩
      · simp only [hν]
        ring
      · simp only [hν]
        ring
    have hne' : ∀ n : ℤ, ν ≠ ⟨lam, 2 * Real.pi * n / T⟩ := by
      intro n hn
      apply hne n
      have hre : κ⁻¹ * μ.re = lam := congrArg Complex.re hn
      have him : κ⁻¹ * μ.im = 2 * Real.pi * n / T := congrArg Complex.im hn
      apply Complex.ext
      · simp only
        rw [← hre, mul_inv_cancel_left₀ hκ0]
      · simp only
        rw [← hT] at him
        have hT'0 : T' ≠ 0 := (hX.2.1.trans_le hX.2.2).ne'
        field_simp at him ⊢
        linarith
    have h1 := hgap ν hν' hne'
    simp only [hν] at h1
    have h2 : κ * (lam + δ) ≤ κ * (κ⁻¹ * μ.re) := mul_le_mul_of_nonneg_left h1 hκ.le
    rw [mul_inv_cancel_left₀ hκ0] at h2
    linarith
  · -- item 4
    intro μ φ hφ hnn ⟨X, hX, hX0⟩
    have h1 := h4 (κ⁻¹ * μ) (fun X => φ (X.1, κ⁻¹ * X.2))
      (back 1 φ _ _ _ hφ (fun X => by ring) (fun X => by ring))
      (fun Y hY => hnn _ (hmapi Y hY))
      ⟨(X.1, κ * X.2), hmapo X hX, by simpa only [pt_inv' hκ0] using hX0⟩
    rw [← h1, mul_inv_cancel_left₀ hκ0]

end ReactionDiffusionLib.LamLou.Internal.Ch02Freq

end
