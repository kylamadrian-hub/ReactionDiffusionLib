/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.Algebra.Support

/-!
# Exponential upper barriers

`u ≤ e^{−(x − 2t − x₁)}` for `u₀` supported in a left half-line, and
`v ≤ M e^{−λ_v(c₁)(x − c₁t)}` when `|v₀ e^{λ_v(c₁)x}| ≤ M`, `c₁ ≥ 2√(rd)`. Paper (Girardin–Lam,
arXiv:1803.00454v5): the super-solutions `w̄` of §1.1.3 / Lemma 4.8 type estimates used in §3.

Generic form (`le_expBarrier`): a solution `W ∈ [0, 1]` of `W_t − D W_xx = ρW(1 − W − e)` with
`e ≥ 0` lies below `min(1, A e^{−λ(x − ct)})` when `λc − Dλ² − ρ ≥ 0` and this holds at `t = 0`
(scalar comparison `scalar_comparisonD`; `1` and the exponential are supersolutions).

## Main statements

* `le_expBarrier`, `u_le_exp`, `v_le_exp`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison

/-- `C^{2,1}` structure of `A e^{−λ(x − ct)}`. -/
theorem hasC21_expBarrier (A lam c : ℝ) (O : Set (ℝ × ℝ)) :
    HasC21 (fun p => A * exp (-(lam * (p.2 - c * p.1))))
      (fun p => A * exp (-(lam * (p.2 - c * p.1))) * (lam * c))
      (fun p => A * exp (-(lam * (p.2 - c * p.1))) * (-lam))
      (fun p => A * exp (-(lam * (p.2 - c * p.1))) * (-lam) * (-lam)) O := by
  refine ⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, by fun_prop, by fun_prop, by fun_prop⟩
  · have h : HasDerivAt (fun s => -(lam * (p.2 - c * s))) (lam * c) p.1 := by
      have := ((hasDerivAt_id p.1).const_mul c).const_sub p.2 |>.const_mul lam |>.neg
      exact this.congr_deriv (by simp)
    exact (h.exp.const_mul A).congr_deriv (by ring)
  · have h : HasDerivAt (fun y => -(lam * (y - c * p.1))) (-lam) p.2 := by
      have := ((hasDerivAt_id p.2).sub_const (c * p.1)).const_mul lam |>.neg
      exact this.congr_deriv (by simp)
    exact (h.exp.const_mul A).congr_deriv (by ring)
  · have h : HasDerivAt (fun y => -(lam * (y - c * p.1))) (-lam) p.2 := by
      have := ((hasDerivAt_id p.2).sub_const (c * p.1)).const_mul lam |>.neg
      exact this.congr_deriv (by simp)
    exact ((h.exp.const_mul A).mul_const (-lam)).congr_deriv (by ring)

/-- **Exponential barrier.** Let `W` be a `C^{2,1}` solution on `(0, ∞) × ℝ` of
`W_t − D W_xx = ρW(1 − W − e)`, `0 ≤ e ≤ K`, `0 ≤ W ≤ 1` for `t ≥ 0`, continuous on
`[0, ∞) × ℝ`. If `λc − Dλ² − ρ ≥ 0`, `A ≥ 0` and `W(0, x) ≤ A e^{−λx}`, then
`W(t, x) ≤ A e^{−λ(x − ct)}`. -/
theorem le_expBarrier {D ρ lam c A K : ℝ} (hD : 0 < D) (hρ : 0 ≤ ρ) (hA : 0 ≤ A)
    (hchar : 0 ≤ lam * c - D * lam ^ 2 - ρ) {W Wt Wx Wxx e : ℝ × ℝ → ℝ}
    (hW : HasC21 W Wt Wx Wxx (Ioi 0 ×ˢ univ)) (hWc : ContinuousOn W (Ici 0 ×ˢ univ))
    (heq : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), Wt p - D * Wxx p = ρ * W p * (1 - W p - e p))
    (he : ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), 0 ≤ e p ∧ e p ≤ K)
    (hW01 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ W p ∧ W p ≤ 1)
    (h0 : ∀ x, W (0, x) ≤ A * exp (-(lam * x))) :
    ∀ t, 0 ≤ t → ∀ x, W (t, x) ≤ A * exp (-(lam * (x - c * t))) := by
  intro t ht x
  have hO : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)) := isOpen_Ioi.prod isOpen_univ
  set f : ℝ × ℝ → ℝ → ℝ := fun p z => ρ * z * (1 - z - e p) with hf
  have hlip : ∀ M' > (0 : ℝ), ∃ L : ℝ, ∀ p ∈ Ioi (0 : ℝ) ×ˢ (univ : Set ℝ), ∀ z z' : ℝ,
      |z| ≤ M' → |z'| ≤ M' → |f p z - f p z'| ≤ L * |z - z'| := by
    intro M' _
    refine ⟨ρ * (1 + 2 * M' + K), fun p hp z z' hz hz' => ?_⟩
    obtain ⟨he0, heK⟩ := he p hp
    have e1 : f p z - f p z' = ρ * ((z - z') * (1 - z - z' - e p)) := by simp only [hf]; ring
    rw [e1, abs_mul, abs_of_nonneg hρ, abs_mul, mul_assoc, mul_comm |z - z'|]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) hρ
    have := abs_le.1 hz
    have := abs_le.1 hz'
    rw [abs_le]; constructor <;> linarith
  have hsub := (isGenSubD_superD_of_eq (f := f) hO hW fun p hp => heq p hp).1
  set E : ℝ × ℝ → ℝ := fun p => A * exp (-(lam * (p.2 - c * p.1))) with hE
  have hEsup : IsGenSuperD D (fun _ => 0) f E (Ioi 0 ×ˢ univ) :=
    isGenSuperD_of_isClassicalSuperD hO ⟨_, _, _, hasC21_expBarrier A lam c _, fun p hp => by
      obtain ⟨he0, -⟩ := he p hp
      simp only [parabolicOpD, hf, hE]
      set X := A * exp (-(lam * (p.2 - c * p.1)))
      have hX : 0 ≤ X := mul_nonneg hA (exp_pos _).le
      have e1 : X * (lam * c) - D * (X * -lam * -lam) - 0 * (X * -lam) - ρ * X * (1 - X - e p) =
          X * (lam * c - D * lam ^ 2 - ρ) + ρ * X * (X + e p) := by ring
      rw [e1]
      have := mul_nonneg hX hchar
      have := mul_nonneg (mul_nonneg hρ hX) (add_nonneg hX he0)
      linarith⟩
  have h1sup : IsGenSuperD D (fun _ => 0) f (fun _ => 1) (Ioi 0 ×ˢ univ) :=
    isGenSuperD_const hO fun p hp => by
      simp only [hf]
      have := mul_nonneg hρ (he p hp).1
      linarith
  have hmin := isGenSuperD_min h1sup hEsup
  have key := scalar_comparisonD (t₀ := 0) (T₁ := t) hD.le hlip
    (hWc.mono (prod_mono Icc_subset_Ici_self subset_rfl))
    (ContinuousOn.inf continuousOn_const (by fun_prop))
    ⟨1, fun p hp => ⟨by
      have := hW01 p hp.1.1
      exact abs_le.2 ⟨by linarith, this.2⟩, by
      rw [abs_le]
      have : 0 ≤ E p := mul_nonneg hA (exp_pos _).le
      exact ⟨by linarith [le_min zero_le_one this], min_le_left _ _⟩⟩⟩
    hsub hmin (fun y => le_min (hW01 (0, y) le_rfl).2 (by
      have := h0 y
      simp only [hE, mul_zero, sub_zero]
      exact this)) t ⟨ht, le_rfl⟩ x
  exact key.trans (min_le_right _ _)

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **`u ≤ e^{−(x − 2t − x₁)}`** for `u₀` supported in `(−∞, x₀]`. -/
theorem u_le_exp (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hsupp : ∃ x₀, tsupport u₀ ⊆ Iic x₀) :
    ∃ x₁ : ℝ, ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (-(x - 2 * t - x₁)) := by
  obtain ⟨x₀, hx₀⟩ := hsupp
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  refine ⟨x₀, fun t ht x => ?_⟩
  have key := le_expBarrier (D := 1) (ρ := 1) (lam := 1) (c := 2) (A := exp x₀) (K := a)
    one_pos zero_le_one (exp_pos _).le (by norm_num) hU hsol.1
    (e := fun p => a * v p.1 p.2)
    (fun p hp => by
      rw [hUeq p hp]; change _ = 1 * u p.1 p.2 * (1 - u p.1 p.2 - a * v p.1 p.2); ring)
    (fun p hp => by
      have h1 := hmem p.1 (le_of_lt hp.1) p.2
      exact ⟨mul_nonneg ha h1.2.1, by nlinarith [h1.2.2]⟩)
    (fun p hp => ⟨(hmem p.1 hp p.2).1.1, (hmem p.1 hp p.2).1.2⟩)
    (fun y => by
      change u 0 y ≤ _
      rw [(hsol.2.2.2.2.2.1 y).1]
      by_cases hy : y ≤ x₀
      · have h1 : 1 ≤ exp x₀ * exp (-(1 * y)) := by
          rw [← exp_add]; exact one_le_exp (by linarith)
        exact (hu₀I y).2.trans h1
      · have : u₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hx₀ h)
        rw [this]; positivity) t ht x
  have e : exp x₀ * exp (-(1 * (x - 2 * t))) = exp (-(x - 2 * t - x₀)) := by
    rw [← exp_add]; ring_nf
  change u t x ≤ _ at key
  rwa [e] at key

/-- **`v ≤ M e^{−λ_v(c₁)(x − c₁t)}`** when `|v₀ e^{λ_v(c₁)x}| ≤ M`, `c₁ ≥ 2√(rd)`. -/
theorem v_le_exp (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c₁ M : ℝ}
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) (hM : ∀ x, |v₀ x * exp (lambdaV d r c₁ * x)| ≤ M) :
    ∀ t, 0 ≤ t → ∀ x, v t x ≤ M * exp (-(lambdaV d r c₁ * (x - c₁ * t))) := by
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hsq : 4 * r * d ≤ c₁ ^ 2 := by
    have h1 := Real.sq_sqrt (mul_pos hr hd).le
    have h2 := Real.sqrt_nonneg (r * d)
    nlinarith
  have hchar := lambdaV_char (r := r) hd hsq
  intro t ht x
  have key := le_expBarrier (D := d) (ρ := r) (lam := lambdaV d r c₁) (c := c₁) (A := M)
    (K := b) hd hr.le hM0 (by linarith) hV hsol.2.1
    (e := fun p => b * u p.1 p.2)
    (fun p hp => by rw [hVeq p hp]; rfl)
    (fun p hp => by
      have h1 := hmem p.1 (le_of_lt hp.1) p.2
      exact ⟨mul_nonneg hb h1.1.1, by nlinarith [h1.1.2]⟩)
    (fun p hp => ⟨(hmem p.1 hp p.2).2.1, (hmem p.1 hp p.2).2.2⟩)
    (fun y => by
      change v 0 y ≤ _
      rw [(hsol.2.2.2.2.2.1 y).2]
      have h1 := (abs_le.1 (hM y)).2
      have h2 : 0 < exp (lambdaV d r c₁ * y) := exp_pos _
      have e : M * exp (-(lambdaV d r c₁ * y)) = M / exp (lambdaV d r c₁ * y) := by
        rw [exp_neg, div_eq_mul_inv]
      rw [e, le_div_iff₀ h2]
      exact h1) t ht x
  exact key

end GirardinLam.Internal

end
