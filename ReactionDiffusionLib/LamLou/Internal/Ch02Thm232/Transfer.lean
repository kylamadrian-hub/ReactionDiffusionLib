/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionGloballyAsymptoticallyStable
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSUnit

/-!
# Transfers for (2.35): exchange of the species with rescaling, change of `m` (internal)

Lam–Lou §2.3, system (2.35) `τ u_t − d₁Δu = u(m − u − v)`, `v_t − d₂Δv = v(m − u − v)`.
If `(u, v)` solves (2.35) with `(τ, d₁, d₂, m)`, then `(v/τ, u/τ)` solves (2.35) with
`(1/τ, d₂/τ, d₁/τ, m/τ)`: the first equation divided by `τ²` becomes the second one and
vice versa. This reduces Theorem 2.3.2 (ii) (`τ < 1`, target `(ũ, 0)`) to part (i)
(`1/τ > 1`, target `(0, ṽ)`).

* `isC21On_const_mul`, `nonDivergenceOp_smul_one`, boundary conditions under scaling;
* `isCompetitionNeumannSolution_swap_scale`, `isCompetitionGAS_swap_scale`;
* `isCompetitionNeumannSolution_congr_m`, `isCompetitionGAS_congr_m` (only the values of `m`
  on `Ω × (0, ∞)` matter);
* `isPeriodicStrong_const_mul`, `isPeriodicStrong_congr_c`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.isCompetitionNeumannSolution_swap_scale`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.isCompetitionGAS_swap_scale`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open MeasureTheory Set Filter TauCeti.PDE

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `C^{2,1}` regularity is preserved by constant multiples. -/
theorem isC21On_const_mul {V : Set (E × ℝ)} {u : E × ℝ → ℝ} (k : ℝ) (h : IsC21On V u) :
    IsC21On V (fun X => k * u X) := by
  obtain ⟨hV, h1, h2, h3⟩ := h
  have e : ∀ t : ℝ, (fun y => k * u (y, t)) = k • (fun y => u (y, t)) := fun _ => rfl
  have e2 : ∀ t : ℝ, fderiv ℝ (fderiv ℝ (fun y => k * u (y, t))) =
      k • fderiv ℝ (fderiv ℝ (fun y => u (y, t))) := fun t => by
    rw [e t, fderiv_const_smul_field, fderiv_const_smul_field]
  refine ⟨hV, contDiffOn_const.mul h1, fun X hX => ?_, ?_⟩
  · rw [e X.2, fderiv_const_smul_field]
    exact (h2 X hX).const_smul k
  · simp only [e2, Pi.smul_apply]
    exact h3.const_smul k

/-- The operator `d Δ` in the `nonDivergenceOp` form. -/
theorem nonDivergenceOp_smul_one (c : ℝ) (f : E → ℝ) (x : E) :
    nonDivergenceOp (fun _ => c • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0) (fun _ => 0) f x =
      c * ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  simp [nonDivergenceOp_apply, Matrix.smul_apply, Matrix.one_apply, Finset.mul_sum]

/-- `Δ (k f) = k Δ f`. -/
theorem lap_const_mul (k : ℝ) (f : E → ℝ) (x : E) :
    ∑ i, fderiv ℝ (fderiv ℝ (fun y => k * f y)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) =
      k * ∑ i, fderiv ℝ (fderiv ℝ f) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single i 1) := by
  have e : (fun y => k * f y) = k • f := rfl
  rw [e, fderiv_const_smul_field, fderiv_const_smul_field, Finset.mul_sum]
  rfl

/-- Boundary subsolutions (`g = 0`) under nonnegative constant multiples. -/
theorem boundarySub_const_mul {Ω : Set E} {I J : Set ℝ} {p : E × ℝ → E} {p0 u : E × ℝ → ℝ}
    {k : ℝ} (hk : 0 ≤ k) (h : IsParabolicClassicalBoundarySubsolution Ω I J p p0 0 u) :
    IsParabolicClassicalBoundarySubsolution Ω I J p p0 0 (fun X => k * u X) := by
  obtain ⟨hc, Du, hDc, hD, hb⟩ := h
  refine ⟨continuousOn_const.mul hc, fun X => k • Du X, hDc.const_smul k,
    fun X hX => (hD X hX).const_mul k, fun X hX => ?_⟩
  have := hb X hX
  simp only [Pi.zero_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
  nlinarith

/-- Boundary supersolutions (`g = 0`) under nonnegative constant multiples. -/
theorem boundarySuper_const_mul {Ω : Set E} {I J : Set ℝ} {p : E × ℝ → E} {p0 u : E × ℝ → ℝ}
    {k : ℝ} (hk : 0 ≤ k) (h : IsParabolicClassicalBoundarySupersolution Ω I J p p0 0 u) :
    IsParabolicClassicalBoundarySupersolution Ω I J p p0 0 (fun X => k * u X) := by
  obtain ⟨hc, Du, hDc, hD, hb⟩ := h
  refine ⟨continuousOn_const.mul hc, fun X => k • Du X, hDc.const_smul k,
    fun X hX => (hD X hX).const_mul k, fun X hX => ?_⟩
  have := hb X hX
  simp only [Pi.zero_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul] at this ⊢
  nlinarith

/-- **Exchange of the species with rescaling.** If `(u, v)` solves (2.35) with
`(τ, d₁, d₂, m)`, then `(v/τ, u/τ)` solves (2.35) with `(1/τ, d₂/τ, d₁/τ, m/τ)` (all data
given up to pointwise equality). -/
theorem isCompetitionNeumannSolution_swap_scale {Ω : Set E} {τ d₁ d₂ : ℝ} (hτ : 0 < τ)
    {m u v : E × ℝ → ℝ} (h : IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v)
    {τ' d₁' d₂' : ℝ} {m' u' v' : E × ℝ → ℝ} (e1 : τ' = τ⁻¹) (e2 : d₁' = τ⁻¹ * d₂)
    (e3 : d₂' = τ⁻¹ * d₁) (em : ∀ X, m' X = τ⁻¹ * m X) (eu : ∀ X, u' X = τ⁻¹ * v X)
    (ev : ∀ X, v' X = τ⁻¹ * u X) :
    IsCompetitionNeumannSolution Ω τ' d₁' d₂' m' u' v' := by
  obtain ⟨hu, hv, hu2, hv2, heq, hus, husp, hvs, hvsp⟩ := h
  have fm : m' = fun X => τ⁻¹ * m X := funext em
  have fu : u' = fun X => τ⁻¹ * v X := funext eu
  have fv : v' = fun X => τ⁻¹ * u X := funext ev
  subst e1 e2 e3 fm fu fv
  have hk : (0 : ℝ) ≤ τ⁻¹ := inv_nonneg.2 hτ.le
  refine ⟨continuousOn_const.mul hv, continuousOn_const.mul hu, isC21On_const_mul _ hv2,
    isC21On_const_mul _ hu2, fun X hX => ?_, boundarySub_const_mul hk hvs,
    boundarySuper_const_mul hk hvsp, boundarySub_const_mul hk hus,
    boundarySuper_const_mul hk husp⟩
  obtain ⟨h1, h2⟩ := heq X hX
  simp only [nonDivergenceOp_smul_one] at h1 h2 ⊢
  rw [deriv_const_mul_field, deriv_const_mul_field, lap_const_mul, lap_const_mul]
  have hτ0 : τ ≠ 0 := hτ.ne'
  constructor
  · field_simp
    linear_combination h2
  · field_simp
    linear_combination h1

/-- (2.35) depends on `m` only through its values on `Ω × (0, ∞)`. -/
theorem isCompetitionNeumannSolution_congr_m {Ω : Set E} {τ d₁ d₂ : ℝ} {m m' u v : E × ℝ → ℝ}
    (hm : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), m X = m' X)
    (h : IsCompetitionNeumannSolution Ω τ d₁ d₂ m u v) :
    IsCompetitionNeumannSolution Ω τ d₁ d₂ m' u v := by
  obtain ⟨hu, hv, hu2, hv2, heq, hrest⟩ := h
  refine ⟨hu, hv, hu2, hv2, fun X hX => ?_, hrest⟩
  rw [← hm X hX]
  exact heq X hX

/-- Global asymptotic stability depends on `m` only through its values on `Ω × (0, ∞)`. -/
theorem isCompetitionGAS_congr_m {Ω : Set E} {τ d₁ d₂ : ℝ} {m m' U V : E × ℝ → ℝ}
    (hm : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), m X = m' X)
    (h : IsCompetitionGloballyAsymptoticallyStable Ω τ d₁ d₂ m U V) :
    IsCompetitionGloballyAsymptoticallyStable Ω τ d₁ d₂ m' U V := by
  have hm' : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), m' X = m X := fun X hX => (hm X hX).symm
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ε hε => ?_, fun u v huv => h2 u v (isCompetitionNeumannSolution_congr_m hm' huv)⟩
  obtain ⟨δ, hδ, hs⟩ := h1 ε hε
  exact ⟨δ, hδ, fun u v huv => hs u v (isCompetitionNeumannSolution_congr_m hm' huv)⟩

/-- **Global asymptotic stability under the exchange with rescaling.** -/
theorem isCompetitionGAS_swap_scale {Ω : Set E} {τ d₁ d₂ : ℝ} (hτ : 0 < τ)
    {m U V : E × ℝ → ℝ} (h : IsCompetitionGloballyAsymptoticallyStable Ω τ d₁ d₂ m U V)
    {τ' d₁' d₂' : ℝ} {m' U' V' : E × ℝ → ℝ} (e1 : τ' = τ⁻¹) (e2 : d₁' = τ⁻¹ * d₂)
    (e3 : d₂' = τ⁻¹ * d₁) (em : ∀ X, m' X = τ⁻¹ * m X) (eU : ∀ X, U' X = τ⁻¹ * V X)
    (eV : ∀ X, V' X = τ⁻¹ * U X) :
    IsCompetitionGloballyAsymptoticallyStable Ω τ' d₁' d₂' m' U' V' := by
  have hτ0 : τ ≠ 0 := hτ.ne'
  have hτ' : 0 < τ' := e1 ▸ inv_pos.2 hτ
  -- back transfer of solutions of the new problem
  have back : ∀ u v : E × ℝ → ℝ, IsCompetitionNeumannSolution Ω τ' d₁' d₂' m' u v →
      IsCompetitionNeumannSolution Ω τ d₁ d₂ m (fun X => τ * v X) (fun X => τ * u X) := by
    intro u v huv
    refine isCompetitionNeumannSolution_swap_scale hτ' huv (by rw [e1, inv_inv])
      (by rw [e1, e3, inv_inv]; field_simp) (by rw [e1, e2, inv_inv]; field_simp)
      (fun X => by rw [e1, em, inv_inv]; field_simp) (fun X => by rw [e1, inv_inv])
      (fun X => by rw [e1, inv_inv])
  have sc : ∀ a b : ℝ, |a - τ⁻¹ * b| = τ⁻¹ * |τ * a - b| := fun a b => by
    rw [← abs_of_pos (inv_pos.2 hτ), ← abs_mul, abs_of_pos (inv_pos.2 hτ)]
    congr 1
    field_simp
  have key : ∀ (u v : E × ℝ → ℝ) (X : E × ℝ),
      |u X - U' X| + |v X - V' X| = τ⁻¹ * (|τ * v X - U X| + |τ * u X - V X|) := by
    intro u v X
    rw [eU, eV, sc, sc]
    ring
  have hdata : ∀ u v : E × ℝ → ℝ, (∀ x ∈ closure Ω, 0 ≤ u (x, 0) ∧ 0 ≤ v (x, 0)) →
      ∀ x ∈ closure Ω, 0 ≤ τ * v (x, 0) ∧ 0 ≤ τ * u (x, 0) := fun u v h x hx =>
    ⟨mul_nonneg hτ.le (h x hx).2, mul_nonneg hτ.le (h x hx).1⟩
  have hne : ∀ w : E × ℝ → ℝ, (∃ x ∈ closure Ω, w (x, 0) ≠ 0) →
      ∃ x ∈ closure Ω, τ * w (x, 0) ≠ 0 := fun w ⟨x, hx, h⟩ => ⟨x, hx, mul_ne_zero hτ0 h⟩
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun ε hε => ?_, fun u v huv h0 hu0 hv0 ε hε => ?_⟩
  · obtain ⟨δ, hδ, hs⟩ := h1 (τ * ε) (mul_pos hτ hε)
    refine ⟨τ⁻¹ * δ, mul_pos (inv_pos.2 hτ) hδ, fun u v huv h0 hu0 hv0 hd t ht x hx => ?_⟩
    have hd' : ∀ x ∈ closure Ω, |τ * v (x, 0) - U (x, 0)| + |τ * u (x, 0) - V (x, 0)| < δ := by
      intro y hy
      have := hd y hy
      rwa [key, inv_mul_lt_iff₀ hτ, ← mul_assoc, mul_inv_cancel₀ hτ0, one_mul] at this
    have := hs _ _ (back u v huv) (hdata u v h0) (hne v hv0) (hne u hu0) hd' t ht x hx
    rw [key, inv_mul_lt_iff₀ hτ]
    exact this
  · obtain ⟨T, hT⟩ := h2 _ _ (back u v huv) (hdata u v h0) (hne v hv0) (hne u hu0) (τ * ε)
      (mul_pos hτ hε)
    refine ⟨T, fun t ht x hx => ?_⟩
    have := hT t ht x hx
    rw [key, inv_mul_lt_iff₀ hτ]
    exact this

/-- Periodic strong solutions (source `0`) under nonnegative constant multiples. -/
theorem isPeriodicStrong_const_mul {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c p0 u : E × ℝ → ℝ} {k : ℝ} (hk : 0 ≤ k)
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u (fun _ => 0)) :
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 (fun X => k * u X) (fun _ => 0) := by
  obtain ⟨hs, hsub, hsup, hper⟩ := h
  refine ⟨fun q hq => ?_, boundarySub_const_mul hk hsub, boundarySuper_const_mul hk hsup,
    fun x hx => by simp only [hper x hx]⟩
  obtain ⟨ut, ux, uxx, hW, hae⟩ := hs q hq
  refine ⟨fun X => k * ut X, fun i X => k * ux i X, fun i j X => k * uxx i j X,
    Ch01KS.isW21pSobolev_const_mul k hW, hae.mono fun X hX => ?_⟩
  have e1 : ∑ i, ∑ j, a X i j * (k * uxx i j X) = k * ∑ i, ∑ j, a X i j * uxx i j X := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, b X i * (k * ux i X) = k * ∑ i, b X i * ux i X := by
    simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  linear_combination k * hX

/-- Periodic strong solutions depend on `c` only through its values on `Ω × (0, T]`. -/
theorem isPeriodicStrong_congr_c {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c c' p0 u f : E × ℝ → ℝ} (hcc : ∀ X ∈ Ω ×ˢ Ioc 0 T, c X = c' X)
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f) (hΩ : IsOpen Ω) :
    IsPeriodicParabolicStrongSolution Ω T a b c' p p0 u f := by
  obtain ⟨hs, hrest⟩ := h
  refine ⟨fun q hq => ?_, hrest⟩
  obtain ⟨ut, ux, uxx, hW, hae⟩ := hs q hq
  refine ⟨ut, ux, uxx, hW, ?_⟩
  filter_upwards [hae, ae_restrict_mem (hΩ.measurableSet.prod measurableSet_Ioc)] with X hX hm
  rw [← hcc X hm]
  exact hX

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

end
