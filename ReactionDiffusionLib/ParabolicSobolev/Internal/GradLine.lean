/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicSobolev.Internal.PoincareStep

/-!
# Time oscillation of a spatial derivative, pointwise (difference quotients)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Lemma 4.2.2 (3): the oscillation in time of `D_j v` is controlled by `∂_t v` and `D_j D_j v`,
although `∂_t D_j v` is not available. Krylov averages `D_j v` against a bump and integrates by
parts; here the bump is replaced by a difference quotient along `e_j`, which needs only the
one-dimensional fundamental theorem of calculus:
with `A(t) = r⁻¹ (v(t, x + r e_j) − v(t, x)) = r⁻¹ ∫_0^r D_j v(t, x + σ e_j) dσ`,
* `‖D_j v(t, x) − A(t)‖ ≤ ∫_0^r ‖D_j D_j v(t, x + σ e_j)‖ dσ`;
* `‖A(t) − A(t')‖ ≤ r⁻¹ (∫_I ‖∂_t v(·, x + r e_j)‖ + ∫_I ‖∂_t v(·, x)‖)` for `t, t' ∈ I`.

All derivatives are along coordinate lines, at every point of `ℝ × ℝ^d` (whole-space setting).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicSobolev

open MeasureTheory Set intervalIntegral

variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem update_add_smul_single (x : Fin d → ℝ) (j : Fin d) (σ σ' : ℝ) :
    Function.update (x + σ • Pi.single j (1 : ℝ)) j (σ' + x j) = x + σ' • Pi.single j (1 : ℝ) := by
  funext i
  by_cases h : i = j
  · subst h; simp [add_comm]
  · simp [h]

/-- A derivative along the coordinate lines `s ↦ F(t, update y j s)` is the derivative of
`σ ↦ F(t, x + σ e_j)`. -/
theorem hasDerivAt_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G G' : ℝ × (Fin d → ℝ) → E} {j : Fin d}
    (hG : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => G (z.1, Function.update z.2 j s)) (G' z) (z.2 j))
    (t : ℝ) (x : Fin d → ℝ) (σ : ℝ) :
    HasDerivAt (fun σ' => G (t, x + σ' • Pi.single j (1 : ℝ)))
      (G' (t, x + σ • Pi.single j (1 : ℝ))) σ := by
  set y := x + σ • Pi.single j (1 : ℝ) with hydef
  have h : HasDerivAt (fun s => G (t, Function.update y j s)) (G' (t, y)) (y j) := hG (t, y)
  have hy : y j = σ + x j := by simp [hydef, add_comm]
  rw [hy] at h
  have hcomp : (fun σ' => G (t, x + σ' • Pi.single j (1 : ℝ))) =
      (fun s => G (t, Function.update y j s)) ∘ (fun σ' => σ' + x j) := by
    funext σ'
    simp only [Function.comp, hydef, update_add_smul_single]
  rw [hcomp]
  have h2 : HasDerivAt (fun σ' : ℝ => σ' + x j) 1 σ := (hasDerivAt_id σ).add_const _
  simpa using h.scomp σ h2

/-- `D_j v` against its difference quotient: `‖g(t,x) − r⁻¹(v(t, x + r e_j) − v(t,x))‖ ≤
∫_0^r ‖D_j g(t, x + σ e_j)‖ dσ`, where `g = D_j v`. -/
theorem norm_sub_diffQuot_le {v g gx : ℝ × (Fin d → ℝ) → F} {j : Fin d}
    (hv : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => v (z.1, Function.update z.2 j s)) (g z) (z.2 j))
    (hg : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => g (z.1, Function.update z.2 j s)) (gx z) (z.2 j))
    (hcg : Continuous g) (hcgx : Continuous gx) (t : ℝ) (x : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    ‖g (t, x) - r⁻¹ • (v (t, x + r • Pi.single j (1 : ℝ)) - v (t, x))‖ ≤
      ∫ σ in Icc 0 r, ‖gx (t, x + σ • Pi.single j (1 : ℝ))‖ := by
  set C := ∫ σ in Icc 0 r, ‖gx (t, x + σ • Pi.single j (1 : ℝ))‖
  let G : ℝ → F := fun σ => g (t, x + σ • Pi.single j (1 : ℝ))
  have hline : Continuous fun σ : ℝ => (t, x + σ • Pi.single j (1 : ℝ)) := by fun_prop
  have hGc : Continuous G := hcg.comp hline
  have hftc : v (t, x + r • Pi.single j (1 : ℝ)) - v (t, x) = ∫ σ in (0 : ℝ)..r, G σ := by
    rw [integral_eq_sub_of_hasDerivAt (fun σ _ => hasDerivAt_line hv t x σ)
      (hGc.intervalIntegrable _ _)]
    simp
  have hG0 : G 0 = g (t, x) := by simp [G]
  have hbound : ∀ σ ∈ uIoc (0 : ℝ) r, ‖G 0 - G σ‖ ≤ C := by
    intro σ hσ
    rw [uIoc_of_le hr.le] at hσ
    exact norm_sub_le_integral_norm_deriv (g := G)
      (g' := fun s => gx (t, x + s • Pi.single j (1 : ℝ)))
      (fun s _ => hasDerivAt_line hg t x s)
      (by fun_prop : Continuous fun s : ℝ => gx (t, x + s • Pi.single j (1 : ℝ))).continuousOn
      ⟨le_rfl, hr.le⟩ ⟨hσ.1.le, hσ.2⟩
  have heq : g (t, x) - r⁻¹ • (v (t, x + r • Pi.single j (1 : ℝ)) - v (t, x)) =
      r⁻¹ • ∫ σ in (0 : ℝ)..r, (G 0 - G σ) := by
    rw [hftc, integral_sub intervalIntegrable_const (hGc.intervalIntegrable _ _),
      intervalIntegral.integral_const, smul_sub, smul_smul, sub_zero, inv_mul_cancel₀ hr.ne',
      one_smul, hG0]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
  have h := norm_integral_le_of_norm_le_const hbound
  rw [sub_zero, abs_of_pos hr] at h
  calc r⁻¹ * ‖∫ σ in (0 : ℝ)..r, (G 0 - G σ)‖ ≤ r⁻¹ * (C * r) := by gcongr
    _ = C := by field_simp

/-- **Pointwise time oscillation of `D_j v`.** For `t, t' ∈ [a, b]`:
`‖g(t,x) − g(t',x)‖ ≤ C(t) + C(t') + r⁻¹ (β(x + r e_j) + β(x))`, with
`C(t) = ∫_0^r ‖D_j g(t, x + σ e_j)‖ dσ` and `β(y) = ∫_a^b ‖∂_t v(s, y)‖ ds`. -/
theorem norm_grad_time_osc_le {v vt g gx : ℝ × (Fin d → ℝ) → F} {j : Fin d}
    (hvt : ∀ z : ℝ × (Fin d → ℝ), HasDerivAt (fun s => v (s, z.2)) (vt z) z.1)
    (hv : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => v (z.1, Function.update z.2 j s)) (g z) (z.2 j))
    (hg : ∀ z : ℝ × (Fin d → ℝ),
      HasDerivAt (fun s => g (z.1, Function.update z.2 j s)) (gx z) (z.2 j))
    (hcvt : Continuous vt) (hcg : Continuous g) (hcgx : Continuous gx)
    {a b t t' : ℝ} (ht : t ∈ Icc a b) (ht' : t' ∈ Icc a b) (x : Fin d → ℝ) {r : ℝ}
    (hr : 0 < r) :
    ‖g (t, x) - g (t', x)‖ ≤
      (∫ σ in Icc 0 r, ‖gx (t, x + σ • Pi.single j (1 : ℝ))‖) +
      (∫ σ in Icc 0 r, ‖gx (t', x + σ • Pi.single j (1 : ℝ))‖) +
      r⁻¹ * ((∫ s in Icc a b, ‖vt (s, x + r • Pi.single j (1 : ℝ))‖) +
        ∫ s in Icc a b, ‖vt (s, x)‖) := by
  have h1 := norm_sub_diffQuot_le hv hg hcg hcgx t x hr
  have h2 := norm_sub_diffQuot_le hv hg hcg hcgx t' x hr
  set y := x + r • Pi.single j (1 : ℝ)
  set A : ℝ → F := fun τ => r⁻¹ • (v (τ, y) - v (τ, x))
  have hβ : ∀ w : Fin d → ℝ, ‖v (t, w) - v (t', w)‖ ≤ ∫ s in Icc a b, ‖vt (s, w)‖ := fun w =>
    norm_sub_le_integral_norm_deriv (g := fun s => v (s, w)) (g' := fun s => vt (s, w))
      (fun s _ => hvt (s, w)) (hcvt.comp (by fun_prop)).continuousOn ht ht'
  have hA : ‖A t - A t'‖ ≤ r⁻¹ * ((∫ s in Icc a b, ‖vt (s, y)‖) +
      ∫ s in Icc a b, ‖vt (s, x)‖) := by
    simp only [A]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    gcongr
    calc ‖v (t, y) - v (t, x) - (v (t', y) - v (t', x))‖
        = ‖(v (t, y) - v (t', y)) - (v (t, x) - v (t', x))‖ := by congr 1; abel
      _ ≤ ‖v (t, y) - v (t', y)‖ + ‖v (t, x) - v (t', x)‖ := norm_sub_le _ _
      _ ≤ _ := add_le_add (hβ y) (hβ x)
  rw [norm_sub_rev] at h2
  calc ‖g (t, x) - g (t', x)‖ ≤ ‖g (t, x) - A t‖ + ‖A t - A t'‖ + ‖A t' - g (t', x)‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (A t') _).trans ?_
        exact add_le_add_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
    _ ≤ _ := by
        simp only [A] at hA ⊢
        linarith

end ReactionDiffusionLib.ParabolicSobolev

end
