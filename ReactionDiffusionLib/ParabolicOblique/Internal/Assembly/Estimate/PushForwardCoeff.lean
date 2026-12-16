/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.OperatorPullback
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Solvability
public import ReactionDiffusionLib.ParabolicOblique.Internal.ChangeOfVariables.LpComp
public import ReactionDiffusionLib.ParabolicOblique.Internal.GlobalStraightening.InverseFamily

/-!
# Coefficients pushed forward through a change of variables

Frozen principal coefficients after two changes of variables, pushing coefficients forward,
measurable extensions, and the coefficients of the reverse straightening at the boundary.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* Frozen principal coefficients after two changes of variables: uniform constants
* Pushing the coefficients forward through a `C^{1,1}` change of variables
* Measurable extensions of the coefficients for the flat pieces
* The coefficients of the reverse straightening at the boundary

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001.
-/

/-!
## Frozen principal coefficients after two changes of variables: uniform constants

Boundary pieces of the lattice regulariser, freezing step. Near `∂Ω` the principal coefficients
are transformed twice (flattening with `R`, straightening with `P`):
`ã = congrR (congrR a R) P`. This section gives the constants in a form that is uniform over a
finite chart cover.

* Ellipticity from a bounded left inverse: if `Σ_i Q_{mi} P_{ik} = δ_{mk}` and `|Q| ≤ M_Q`, then
  `|ξ|² ≤ d² M_Q² |Pξ|²` (`sum_sq_le_of_leftInv`), hence the congruence of a `κ`-elliptic
  matrix is `κ′`-elliptic for `κ′ = κ / (1 + d²M²)` whenever `|P|, |Q| ≤ M`
  (`isCh4Coeff_congrR_of_leftInv`), and after two congruences for
  `κ″ = κ / (1 + d²M²)²` (`isCh4Coeff_congrR_congrR`). The constant depends only on `κ, d, M`;
  over a finite cover take `M` as the maximum of the chart bounds (`exists_bound_finset`).
* Oscillation: `|ã − Ã| ≤ oscConst d K_A M · η` when `a, R, P` are within `η` of
  `A, R₀, P₀` entrywise (`abs_congrR_congrR_sub_le`), and the uniform version: if `a, R, P`
  (functions on a pseudometric space) have entrywise moduli of continuity, so has `ã`
  (`exists_osc_congrR_congrR`). For a cut-off `|ζ| ≤ 1`, `|ζ(ã − Ã)| ≤ ε` follows from
  `|ã − Ã| ≤ ε` where `ζ ≠ 0` (`abs_mul_sub_le_of_ne_zero`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing; elliptic case).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.2 (the transformed operator under a change of variables).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open Finset ReactionDiffusionLib.Krylov

variable {d : ℕ}

/-- `|ξ|² ≤ d² M_Q² |Pξ|²` for a left inverse `Q` of `P` with `|Q| ≤ M_Q`. -/
theorem sum_sq_le_of_leftInv {P Q : Fin d → Fin d → ℝ} {MQ : ℝ}
    (hQP : ∀ m k, ∑ i, Q m i * P i k = if m = k then 1 else 0) (hQ : ∀ m i, |Q m i| ≤ MQ)
    (ξ : Fin d → ℝ) :
    ∑ k, ξ k ^ 2 ≤ (d : ℝ) * d * MQ ^ 2 * ∑ i, (∑ k, P i k * ξ k) ^ 2 := by
  have e : ∀ m, ∑ i, Q m i * (∑ k, P i k * ξ k) = ξ m := fun m => by
    simp_rw [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp_rw [← sum_mul, hQP m]
    simp
  have h := sum_sq_mulVec_le hQ (fun i => ∑ k, P i k * ξ k)
  simp only [e] at h
  exact h

/-- **Ellipticity of one congruence with a uniform constant.** -/
theorem isCh4Coeff_congrR_of_leftInv (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsCh4Coeff κ fun _ => A) {P Q : Fin d → Fin d → ℝ}
    {M : ℝ} (hM : 0 < M) (hP : ∀ i k, |P i k| ≤ M) (hQ : ∀ m i, |Q m i| ≤ M)
    (hQP : ∀ m k, ∑ i, Q m i * P i k = if m = k then 1 else 0) :
    IsCh4Coeff (κ / (1 + (d : ℝ) * d * M ^ 2)) fun _ =>
      Matrix.of (congrR (fun i j => A i j) P) := by
  set D : ℝ := (d : ℝ) * d * M ^ 2 with hD
  have hD0 : 0 < D := by
    have : (0 : ℝ) < d := Nat.cast_pos.2 hd
    positivity
  refine isCh4Coeff_congrR hA hP (ℓ := D⁻¹) (fun ξ => ?_) hκ (by positivity) ?_ ?_
  · have h := sum_sq_le_of_leftInv hQP hQ ξ
    rw [inv_mul_le_iff₀ hD0]
    exact h
  · rw [div_le_iff₀ (by positivity), mul_assoc, inv_mul_eq_div, ← mul_div_assoc,
      le_div_iff₀ hD0]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- **Ellipticity after two congruences with a uniform constant** `κ / (1 + d²M²)²`. -/
theorem isCh4Coeff_congrR_congrR (hd : 0 < d) {κ : ℝ} (hκ : 0 < κ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsCh4Coeff κ fun _ => A)
    {R QR P QP : Fin d → Fin d → ℝ} {M : ℝ} (hM : 0 < M)
    (hR : ∀ i k, |R i k| ≤ M) (hQR : ∀ m i, |QR m i| ≤ M)
    (hQRR : ∀ m k, ∑ i, QR m i * R i k = if m = k then 1 else 0)
    (hP : ∀ i k, |P i k| ≤ M) (hQP : ∀ m i, |QP m i| ≤ M)
    (hQPP : ∀ m k, ∑ i, QP m i * P i k = if m = k then 1 else 0) :
    IsCh4Coeff (κ / (1 + (d : ℝ) * d * M ^ 2) ^ 2) fun _ =>
      Matrix.of (congrR (congrR (fun i j => A i j) R) P) := by
  have h1 := isCh4Coeff_congrR_of_leftInv hd hκ hA hM hR hQR hQRR
  have hκ1 : 0 < κ / (1 + (d : ℝ) * d * M ^ 2) := by positivity
  have h2 := isCh4Coeff_congrR_of_leftInv hd hκ1 h1 hM hP hQP hQPP
  rw [div_div, ← sq] at h2
  exact h2

/-- The uniform constant is in `(0, κ]`. -/
theorem kappa_unif_mem {κ M : ℝ} (hκ : 0 < κ) :
    0 < κ / (1 + (d : ℝ) * d * M ^ 2) ^ 2 ∧ κ / (1 + (d : ℝ) * d * M ^ 2) ^ 2 ≤ κ := by
  have h0 : 0 ≤ (d : ℝ) * d * M ^ 2 := by positivity
  have h1 : 1 ≤ (1 + (d : ℝ) * d * M ^ 2) ^ 2 := one_le_pow₀ (by linarith)
  exact ⟨by positivity, div_le_self hκ.le h1⟩

/-- A common positive bound of finitely many reals (chart constants). -/
theorem exists_bound_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ o ∈ s, f o ≤ M := by
  have hs : 0 ≤ ∑ o ∈ s, |f o| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ o ∈ s, |f o|, by linarith, fun o ho => ?_⟩
  have h1 : f o ≤ |f o| := le_abs_self _
  have h2 : |f o| ≤ ∑ o ∈ s, |f o| :=
    single_le_sum (f := fun o => |f o|) (fun _ _ => abs_nonneg _) ho
  linarith

/-- The oscillation constant of the double congruence. -/
def oscConst (d : ℕ) (KA M : ℝ) : ℝ :=
  (d : ℝ) * d * ((d : ℝ) * d * (M ^ 2 + 2 * KA * M) * M ^ 2 + 2 * ((d : ℝ) * d * (KA * M ^ 2)) * M)

theorem oscConst_nonneg {KA M : ℝ} (hKA : 0 ≤ KA) (hM : 0 ≤ M) : 0 ≤ oscConst d KA M := by
  unfold oscConst; positivity

/-- **Oscillation of the double congruence.** -/
theorem abs_congrR_congrR_sub_le {a A R R₀ P P₀ : Fin d → Fin d → ℝ} {KA M η : ℝ}
    (hA : ∀ i j, |A i j| ≤ KA) (hM : 0 ≤ M) (ha : ∀ i j, |a i j - A i j| ≤ η)
    (hR : ∀ i k, |R i k| ≤ M) (hR₀ : ∀ i k, |R₀ i k| ≤ M) (hRR : ∀ i k, |R i k - R₀ i k| ≤ η)
    (hP : ∀ i k, |P i k| ≤ M) (hP₀ : ∀ i k, |P₀ i k| ≤ M) (hPP : ∀ i k, |P i k - P₀ i k| ≤ η)
    (k l : Fin d) :
    |congrR (congrR a R) P k l - congrR (congrR A R₀) P₀ k l| ≤ oscConst d KA M * η := by
  have h1 : ∀ i j, |congrR a R i j - congrR A R₀ i j| ≤
      (d : ℝ) * d * (η * M ^ 2 + 2 * KA * M * η) := abs_congrR_sub_le ha hA hM hR hR₀ hRR
  have h2 : ∀ i j, |congrR A R₀ i j| ≤ (d : ℝ) * d * (KA * M ^ 2) := abs_congrR_le hA hM hR₀
  have h3 := abs_congrR_sub_le h1 h2 hM hP hP₀ hPP k l
  refine h3.trans (le_of_eq ?_)
  unfold oscConst
  ring

/-- **Uniform oscillation.** If `a, R, P` (functions on a pseudometric space, entrywise bounded
by `K_A`, `M`, `M`) have entrywise moduli of continuity, then so has
`ã = congrR (congrR a R) P`. -/
theorem exists_osc_congrR_congrR {X : Type*} [PseudoMetricSpace X]
    {a R P : X → Fin d → Fin d → ℝ} {KA M : ℝ} (hKA : 0 ≤ KA) (hM : 0 ≤ M)
    (haB : ∀ x i j, |a x i j| ≤ KA) (hRB : ∀ x i k, |R x i k| ≤ M)
    (hPB : ∀ x i k, |P x i k| ≤ M)
    (ha : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y, dist x y ≤ ρ → ∀ i j,
      |a x i j - a y i j| ≤ η)
    (hR : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y, dist x y ≤ ρ → ∀ i j,
      |R x i j - R y i j| ≤ η)
    (hP : ∀ η : ℝ, 0 < η → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y, dist x y ≤ ρ → ∀ i j,
      |P x i j - P y i j| ≤ η) :
    ∀ ε : ℝ, 0 < ε → ∃ ρ : ℝ, 0 < ρ ∧ ∀ x y, dist x y ≤ ρ → ∀ k l,
      |congrR (congrR (a x) (R x)) (P x) k l - congrR (congrR (a y) (R y)) (P y) k l| ≤ ε := by
  intro ε hε
  set C := oscConst d KA M
  have hC : 0 ≤ C := oscConst_nonneg hKA hM
  set η := ε / (C + 1)
  have hη : 0 < η := by positivity
  obtain ⟨ρa, hρa, ha'⟩ := ha η hη
  obtain ⟨ρR, hρR, hR'⟩ := hR η hη
  obtain ⟨ρP, hρP, hP'⟩ := hP η hη
  refine ⟨min ρa (min ρR ρP), lt_min hρa (lt_min hρR hρP), fun x y hxy k l => ?_⟩
  have h1 : dist x y ≤ ρa := hxy.trans (min_le_left _ _)
  have h2 : dist x y ≤ ρR := hxy.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h3 : dist x y ≤ ρP := hxy.trans ((min_le_right _ _).trans (min_le_right _ _))
  refine (abs_congrR_congrR_sub_le (haB y) hM (ha' x y h1) (hRB x) (hRB y) (hR' x y h2)
    (hPB x) (hPB y) (hP' x y h3) k l).trans ?_
  calc C * η ≤ (C + 1) * η := by nlinarith
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- A cut-off with `|ζ| ≤ 1` and `|x − A| ≤ ε` where `ζ ≠ 0` gives `|ζ(x − A)| ≤ ε`. -/
theorem abs_mul_sub_le_of_ne_zero {ζ x A ε : ℝ} (hε : 0 ≤ ε) (hζ : |ζ| ≤ 1)
    (h : ζ ≠ 0 → |x - A| ≤ ε) : |ζ * (x - A)| ≤ ε := by
  by_cases hz : ζ = 0
  · simp [hz, hε]
  · rw [abs_mul]
    calc |ζ| * |x - A| ≤ 1 * ε := mul_le_mul hζ (h hz) (abs_nonneg _) zero_le_one
      _ = ε := one_mul ε

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Pushing the coefficients forward through a `C^{1,1}` change of variables

Boundary piece of the regulariser, flat coefficients. `OperatorPull` transports an operator
`L` with coefficients `a, b, c` in the variables `y` to the variables `x`, `y = Φ(t, x)`:
`ã = pullA a Φ`, `b̃ = pullB a b Φ`, `c̃ = c ∘ Ψ`, `Ψ(t, x) = (t, Φ(t, x))`. The regulariser needs
the converse: given coefficients `a₁, b₁, c₁` in the variables `x`, find coefficients
`a_F, b_F, c_F` in the variables `y` whose pull-back is `a₁, b₁, c₁`. With a left inverse `G` of
`Ψ` (`G (Ψ z) = z`), they are solved from `pullA_transA` and `pullB_transBT` backwards:

* `pushA a₁ DΦ G y = Pᵀ (a₁ ∘ G) P`, `P_{ik} = D_iΦ^k ∘ G` (`dPhiT`), and
  `pullA_pushA`: `pullA (pushA a₁) Φ = a₁` (`P R = I` for `R = invJacT`,
  `sum_dPhiT_mul_invJacT`);
* `pushB a₁ b₁ Φt DΦ G k y = (∂_tΦ^k + Σ a₁^{pq} D_pD_qΦ^k + Σ b₁^i D_iΦ^k) ∘ G` and
  `pullB_pushB`: `pullB (pushA a₁) (pushB a₁ b₁) Φ = b₁`;
* **`eLpNorm_push_operator_le`**: for `w = U ∘ Ψ`,
  `‖L₁ w‖_{L_p(Q_T)} ≤ L^{d/p} ‖L_F U‖_{L_p(Q_T)}` with `L₁` the operator of `a₁, b₁, c₁` and `L_F`
  the operator of `pushA, pushB, c₁ ∘ G` (`eLpNorm_pull_operator_le` with these coefficients);
* bounds and measurability: `abs_dPhiT_le` (`|D_iΦ^k| ≤ M`), `abs_pushA_le`, `abs_pushB_le`
  (`|b_F| ≤ H + d² K_a K + d K_b M`, with `|D_pD_qΦ^k| ≤ K` everywhere from `abs_d2PhiT_le`),
  `measurable_dPhiT`, `measurable_pushA`, `measurable_pushB`;
* the freezing: `pushA_timeMap` (the value of `pushA` at `Ψ z₀` is `P(z₀)ᵀ a₁(z₀) P(z₀)`),
  `abs_dPhiT_sub_le`, **`abs_pushA_sub_le`** (oscillation of `a_F` around this frozen matrix) and
  **`isCh4Coeff_pushA_frozen`** (ellipticity of the frozen matrix when `a₁(z₀)` is itself a
  congruence of an elliptic matrix, as after flattening).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  §6.2 (local straightening of the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ} {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

/-- `P R = I` for `P = dPhiT`, `R = invJacT` (from `R P = I`, square matrices). -/
theorem sum_dPhiT_mul_invJacT (h : IsC11Family Φ DΦ Φt K L M H) (z : ℝ × (Fin d → ℝ))
    (m k : Fin d) :
    ∑ i, dPhiT DΦ m i z * invJacT DΦ i k z = if m = k then 1 else 0 := by
  have hRP : (Matrix.of fun m i => invJacT DΦ m i z) * (Matrix.of fun i k => dPhiT DΦ i k z) =
      1 := by
    ext m k
    simp [Matrix.mul_apply, Matrix.one_apply, sum_invJacT_mul_dPhiT h]
  have hPR' : (Matrix.of fun i k => dPhiT DΦ i k z) * (Matrix.of fun m i => invJacT DΦ m i z) =
      1 := mul_eq_one_comm.1 hRP
  have hPR := congrArg (fun A : Matrix (Fin d) (Fin d) ℝ => A m k) hPR'
  simpa [Matrix.mul_apply, Matrix.one_apply] using hPR

/-- The pushed-forward leading coefficients `a_F = Pᵀ (a₁ ∘ G) P`, `P = dPhiT ∘ G`. -/
noncomputable def pushA (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) (y : ℝ × (Fin d → ℝ)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun k l => congrR (fun i j => a₁ (G y) i j) (fun i k => dPhiT DΦ i k (G y)) k l

/-- The pushed-forward first-order coefficients, solved backwards from `pullB_transBT`. -/
noncomputable def pushB (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ) (Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ))
    (G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)) (k : Fin d) (y : ℝ × (Fin d → ℝ)) : ℝ :=
  Φt (G y).1 (G y).2 k + ∑ p, ∑ q, a₁ (G y) p q * d2PhiT DΦ p q k (G y) +
    ∑ i, b₁ i (G y) * dPhiT DΦ i k (G y)

/-- `pullA (pushA a₁) Φ = a₁`. -/
theorem pullA_pushA (h : IsC11Family Φ DΦ Φt K L M H)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ z) = z)
    (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (z : ℝ × (Fin d → ℝ)) (k l : Fin d) :
    pullA (fun i j y => pushA a₁ DΦ G y i j) Φ DΦ z k l = a₁ z k l := by
  simp only [pullA, pushA, Matrix.of_apply, hG]
  exact congrR_congrR_of_inv (sum_dPhiT_mul_invJacT h z) _ k l

/-- `pullB (pushA a₁) (pushB a₁ b₁) Φ = b₁`. -/
theorem pullB_pushB (h : IsC11Family Φ DΦ Φt K L M H)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ z) = z)
    (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (z : ℝ × (Fin d → ℝ)) (i : Fin d) :
    pullB (fun i j y => pushA a₁ DΦ G y i j) (pushB a₁ b₁ Φt DΦ G) Φ Φt DΦ z i = b₁ i z := by
  have e : ∀ k, pushB a₁ b₁ Φt DΦ G k (timeMap Φ z) - Φt z.1 z.2 k -
      ∑ p, ∑ q, pullA (fun i j y => pushA a₁ DΦ G y i j) Φ DΦ z p q * d2PhiT DΦ p q k z =
      ∑ j, b₁ j z * dPhiT DΦ j k z := by
    intro k
    simp only [pushB, hG, pullA_pushA h hG]
    ring
  simp only [pullB, e, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, sum_dPhiT_mul_invJacT h]
  simp

/-- **The pushed-forward operator.** For `w = U ∘ Ψ` (chain-rule derivatives),
`‖L₁ w‖_{L_p(Q_T)} ≤ L^{d/p} ‖L_F U‖_{L_p(Q_T)}`, where `L₁` has the coefficients `a₁, b₁, c₁` and
`L_F` has `pushA a₁, pushB a₁ b₁, c₁ ∘ G`. -/
theorem eLpNorm_push_operator_le (h : IsC11Family Φ DΦ Φt K L M H) {k : Fin d}
    (hΦk : ∀ t x, 0 < Φ t x k ↔ 0 < x k) {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    (hG : ∀ z, G (timeMap Φ z) = z) (T : WithBot ℝ) {p : ℝ≥0∞} (hp : p ≠ ∞)
    (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (c₁ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ) {U Ut : ℝ × (Fin d → ℝ) → ℂ}
    {Ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {Uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hm : AEStronglyMeasurable
      (obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G) (fun y => c₁ (G y)) lam U Ut Ux Uxx)
      (volume.restrict (neumannCyl k T))) :
    eLpNorm (obliqueOpL a₁ b₁ c₁ lam (fun z => U (timeMap Φ z)) (chainDTT Ut Ux Φ Φt)
        (chainDXT Ux Φ DΦ) (chainDXXT Ux Uxx Φ DΦ)) p (volume.restrict (neumannCyl k T)) ≤
      ((L : ℝ≥0∞) ^ (d : ℝ)) ^ (1 / p).toReal *
        eLpNorm (obliqueOpL (pushA a₁ DΦ G) (pushB a₁ b₁ Φt DΦ G) (fun y => c₁ (G y)) lam
          U Ut Ux Uxx) p (volume.restrict (neumannCyl k T)) := by
  have H0 := eLpNorm_pull_operator_le h hΦk T hp (fun i j y => pushA a₁ DΦ G y i j)
    (pushB a₁ b₁ Φt DΦ G) (fun y => c₁ (G y)) lam (u := U) (ut := Ut) (ux := Ux) (uxx := Uxx) hm
  have e : obliqueOpL a₁ b₁ c₁ lam (fun z => U (timeMap Φ z)) (chainDTT Ut Ux Φ Φt)
      (chainDXT Ux Φ DΦ) (chainDXXT Ux Uxx Φ DΦ) = fun z => chainDTT Ut Ux Φ Φt z +
        ∑ i, ∑ j, (pullA (fun i j y => pushA a₁ DΦ G y i j) Φ DΦ z i j : ℂ) *
          chainDXXT Ux Uxx Φ DΦ i j z +
        ∑ i, (pullB (fun i j y => pushA a₁ DΦ G y i j) (pushB a₁ b₁ Φt DΦ G) Φ Φt DΦ z i : ℂ) *
          chainDXT Ux Φ DΦ i z +
        (c₁ (G (timeMap Φ z)) : ℂ) * U (timeMap Φ z) - (lam : ℂ) * U (timeMap Φ z) := by
    funext z
    simp only [obliqueOpL, pullA_pushA h hG, pullB_pushB h hG, hG]
  rw [e]
  exact H0

/-- `|D_iΦ^k| ≤ M`. -/
theorem abs_dPhiT_le (h : IsC11Family Φ DΦ Φt K L M H) (i k : Fin d) (z : ℝ × (Fin d → ℝ)) :
    |dPhiT DΦ i k z| ≤ M := by
  have h1 := norm_le_pi_norm (DΦ z.1 z.2 (Pi.single i 1)) k
  rw [Real.norm_eq_abs] at h1
  refine h1.trans (((DΦ z.1 z.2).le_opNorm _).trans ?_)
  calc ‖DΦ z.1 z.2‖ * ‖(Pi.single i (1 : ℝ) : Fin d → ℝ)‖ ≤ M * 1 :=
        mul_le_mul (h.norm_deriv_le _ _) (norm_single_one_le i) (norm_nonneg _) h.M_nonneg
    _ = M := mul_one _

/-- `|D_iΦ^k(z) − D_iΦ^k(z′)| ≤ ‖D_xΦ(z) − D_xΦ(z′)‖`. -/
theorem abs_dPhiT_sub_le (i k : Fin d) (z z' : ℝ × (Fin d → ℝ)) :
    |dPhiT DΦ i k z - dPhiT DΦ i k z'| ≤ ‖DΦ z.1 z.2 - DΦ z'.1 z'.2‖ := by
  have e : dPhiT DΦ i k z - dPhiT DΦ i k z' = (DΦ z.1 z.2 - DΦ z'.1 z'.2) (Pi.single i 1) k := by
    simp [dPhiT]
  rw [e]
  have h1 := norm_le_pi_norm ((DΦ z.1 z.2 - DΦ z'.1 z'.2) (Pi.single i 1)) k
  rw [Real.norm_eq_abs] at h1
  refine h1.trans ((ContinuousLinearMap.le_opNorm _ _).trans ?_)
  calc _ ≤ ‖DΦ z.1 z.2 - DΦ z'.1 z'.2‖ * 1 :=
        mul_le_mul_of_nonneg_left (norm_single_one_le i) (norm_nonneg _)
    _ = _ := mul_one _

/-- `|a_F| ≤ d² K_a M²`. -/
theorem abs_pushA_le (h : IsC11Family Φ DΦ Φt K L M H)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    {Ka : ℝ} {y : ℝ × (Fin d → ℝ)} (ha : ∀ i j, |a₁ (G y) i j| ≤ Ka) (k l : Fin d) :
    |pushA a₁ DΦ G y k l| ≤ (d : ℝ) * d * (Ka * M ^ 2) :=
  abs_congrR_le ha h.M_nonneg (fun i k => abs_dPhiT_le h i k (G y)) k l

/-- `|b_F| ≤ H + d² K_a K + d K_b M`. -/
theorem abs_pushB_le (h : IsC11Family Φ DΦ Φt K L M H)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} {Ka Kb : ℝ} {y : ℝ × (Fin d → ℝ)}
    (ha : ∀ i j, |a₁ (G y) i j| ≤ Ka) (hb : ∀ i, |b₁ i (G y)| ≤ Kb) (k : Fin d) :
    |pushB a₁ b₁ Φt DΦ G k y| ≤ H + (d : ℝ) * d * (Ka * K) + d * (Kb * M) := by
  have h1 : |Φt (G y).1 (G y).2 k| ≤ H := by
    have := norm_le_pi_norm (Φt (G y).1 (G y).2) k
    rw [Real.norm_eq_abs] at this
    exact this.trans (h.norm_time_le _ _)
  have h2 : |∑ p, ∑ q, a₁ (G y) p q * d2PhiT DΦ p q k (G y)| ≤ (d : ℝ) * d * (Ka * K) := by
    refine abs_sum_sum_le fun p q => ?_
    rw [abs_mul]
    exact mul_le_mul (ha p q) (abs_d2PhiT_le h p q k _) (abs_nonneg _)
      ((abs_nonneg _).trans (ha p q))
  have h3 : |∑ i, b₁ i (G y) * dPhiT DΦ i k (G y)| ≤ d * (Kb * M) := by
    calc |∑ i, b₁ i (G y) * dPhiT DΦ i k (G y)| ≤ ∑ _i : Fin d, Kb * M := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul (hb i) (abs_dPhiT_le h i k _) (abs_nonneg _)
            ((abs_nonneg _).trans (hb i))
      _ = d * (Kb * M) := by simp
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)

theorem measurable_dPhiT (h : IsC11Family Φ DΦ Φt K L M H) (i k : Fin d) :
    Measurable (dPhiT DΦ i k) := by
  have hc : Continuous fun z : ℝ × (Fin d → ℝ) => DΦ z.1 z.2 (Pi.single i 1) :=
    h.continuous_deriv.clm_apply continuous_const
  exact ((continuous_apply k).comp hc).measurable

theorem measurable_pushA (h : IsC11Family Φ DΦ Φt K L M H)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (ha : ∀ i j, Measurable fun z => a₁ z i j)
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : Measurable G) (k l : Fin d) :
    Measurable fun y => pushA a₁ DΦ G y k l := by
  simp only [pushA, Matrix.of_apply, congrR]
  exact Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    ((ha i j).comp hG).mul (((measurable_dPhiT h i k).comp hG).mul
      ((measurable_dPhiT h j l).comp hG))

theorem measurable_pushB (h : IsC11Family Φ DΦ Φt K L M H)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (ha : ∀ i j, Measurable fun z => a₁ z i j)
    {b₁ : Fin d → ℝ × (Fin d → ℝ) → ℝ} (hb : ∀ i, Measurable (b₁ i))
    {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : Measurable G) (k : Fin d) :
    Measurable (pushB a₁ b₁ Φt DΦ G k) := by
  have ht : Measurable fun y => Φt (G y).1 (G y).2 k :=
    (measurable_pi_apply k).comp (h.measurable_time.comp hG)
  refine (ht.add ?_).add ?_
  · exact Finset.measurable_sum _ fun p _ => Finset.measurable_sum _ fun q _ =>
      ((ha p q).comp hG).mul ((measurable_d2PhiT h p q k).comp hG)
  · exact Finset.measurable_sum _ fun i _ => ((hb i).comp hG).mul
      ((measurable_dPhiT h i k).comp hG)

/-- The value of `a_F` at `Ψ z₀`: the frozen matrix `P(z₀)ᵀ a₁(z₀) P(z₀)`. -/
theorem pushA_timeMap {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)} (hG : ∀ z, G (timeMap Φ z) = z)
    (a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (z₀ : ℝ × (Fin d → ℝ)) :
    pushA a₁ DΦ G (timeMap Φ z₀) =
      Matrix.of (congrR (fun i j => a₁ z₀ i j) (fun i k => dPhiT DΦ i k z₀)) := by
  simp [pushA, hG]

/-- **Oscillation of `a_F`.** If `|a₁(G y) − a₁(z₀)| ≤ ε_a`, `|a₁(z₀)| ≤ K_a` and
`‖D_xΦ(G y) − D_xΦ(z₀)‖ ≤ ε_J`, then
`|a_F(y) − P(z₀)ᵀ a₁(z₀) P(z₀)| ≤ d² (ε_a M² + 2 K_a M ε_J)`. -/
theorem abs_pushA_sub_le (h : IsC11Family Φ DΦ Φt K L M H)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {G : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ)}
    {εa εJ Ka : ℝ} {y z₀ : ℝ × (Fin d → ℝ)} (ha : ∀ i j, |a₁ (G y) i j - a₁ z₀ i j| ≤ εa)
    (ha₀ : ∀ i j, |a₁ z₀ i j| ≤ Ka) (hJ : ‖DΦ (G y).1 (G y).2 - DΦ z₀.1 z₀.2‖ ≤ εJ)
    (k l : Fin d) :
    |pushA a₁ DΦ G y k l - congrR (fun i j => a₁ z₀ i j) (fun i k => dPhiT DΦ i k z₀) k l| ≤
      (d : ℝ) * d * (εa * M ^ 2 + 2 * Ka * M * εJ) :=
  abs_congrR_sub_le ha ha₀ h.M_nonneg (fun i k => abs_dPhiT_le h i k _)
    (fun i k => abs_dPhiT_le h i k _) (fun i k => (abs_dPhiT_sub_le i k _ _).trans hJ) k l

/-- **Ellipticity of the frozen matrix.** If `a₁(z₀) = Rᵀ A R` for an elliptic `A` and a matrix
`R` with a left inverse, all entries bounded by `M₀ ≥ max(M, L)`, then
`P(z₀)ᵀ a₁(z₀) P(z₀) ∈ IsCh4Coeff (κ / (1 + d² M₀²)²)`. -/
theorem isCh4Coeff_pushA_frozen (hd : 0 < d) (h : IsC11Family Φ DΦ Φt K L M H) {κ : ℝ}
    (hκ : 0 < κ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : IsCh4Coeff κ fun _ => A)
    {R QR : Fin d → Fin d → ℝ} {M₀ : ℝ} (hM₀ : 0 < M₀) (hR : ∀ i k, |R i k| ≤ M₀)
    (hQR : ∀ m i, |QR m i| ≤ M₀) (hQRR : ∀ m k, ∑ i, QR m i * R i k = if m = k then 1 else 0)
    (hMM : M ≤ M₀) (hLM : (L : ℝ) ≤ M₀)
    {a₁ : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {z₀ : ℝ × (Fin d → ℝ)}
    (ha₁ : ∀ i j, a₁ z₀ i j = congrR (fun i j => A i j) R i j) :
    IsCh4Coeff (κ / (1 + (d : ℝ) * d * M₀ ^ 2) ^ 2) fun _ =>
      Matrix.of (congrR (fun i j => a₁ z₀ i j) (fun i k => dPhiT DΦ i k z₀)) := by
  have e : (fun i j => a₁ z₀ i j) = congrR (fun i j => A i j) R := funext fun i => funext (ha₁ i)
  rw [e]
  exact isCh4Coeff_congrR_congrR hd hκ hA hM₀ hR hQR hQRR
    (fun i k => (abs_dPhiT_le h i k z₀).trans hMM)
    (fun m i => (abs_invJacT_le h m i z₀).trans hLM)
    (fun m k => by
      have := sum_invJacT_mul_dPhiT h z₀ m k
      simpa using this)

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## Measurable extensions of the coefficients for the flat pieces

The flat coefficients of a boundary piece of the regulariser are `pushA a₁`, `pushB a₁ b₁`
(`PushCoeff`), whose measurability (`measurable_pushA`, `measurable_pushB`) needs globally
measurable `a₁`, `b₁`. The coefficients of the problem are only given on `Q = ℝ × Ω`:
`a` uniformly continuous on `Q`, `b`, `c` almost everywhere measurable on `Q` and bounded there.
This section provides globally measurable versions that agree with the given coefficients where
they are used:

* `coeffExt Q a A₀` (`a` on `Q`, the constant matrix `A₀` off `Q`): measurable when the entries
  of `a` are continuous on the measurable set `Q` (`measurable_coeffExt`), equal to `a` on `Q`
  (`coeffExt_of_mem`) and bounded by any common bound of `a` on `Q` and `A₀`
  (`abs_coeffExt_le`). The oscillation of `a` on `Q` is therefore inherited at every point of
  `Q`, as needed by `abs_pushA_sub_le`.
* `exists_measurable_clamp`: an a.e.-measurable `f` on `Q` with `|f| ≤ K` on `Q` has a
  measurable version `f̃` with `|f̃| ≤ K` everywhere and `f̃ = f` a.e. on `Q`.
* `measurable_congrR` (congruence `Rᵀ A R` of measurable entries) for the flattened
  coefficient `a₁ = congrR (a ∘ Ψ) R`.
* `exists_osc_split`: given `ε > 0`, the two oscillation budgets `εa`, `εJ` of
  `abs_pushA_sub_le` with `d² (εa M² + 2 K_a M εJ) ≤ ε`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.4–8.5 (freezing the coefficients near the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Set
open scoped ENNReal NNReal

variable {d : ℕ}

open Classical in
/-- The coefficient `a` on `Q`, extended by the constant matrix `A₀` off `Q`. -/
noncomputable def coeffExt (Q : Set (ℝ × (Fin d → ℝ)))
    (a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A₀ : Matrix (Fin d) (Fin d) ℝ) :
    ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
  fun z => if z ∈ Q then a z else A₀

theorem coeffExt_of_mem {Q : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} (A₀ : Matrix (Fin d) (Fin d) ℝ)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ Q) : coeffExt Q a A₀ z = a z := by
  simp [coeffExt, hz]

theorem measurable_coeffExt {Q : Set (ℝ × (Fin d → ℝ))} (hQ : MeasurableSet Q)
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ}
    (ha : ∀ i j, ContinuousOn (fun z => a z i j) Q) (A₀ : Matrix (Fin d) (Fin d) ℝ)
    (i j : Fin d) : Measurable fun z => coeffExt Q a A₀ z i j := by
  classical
  have e : (fun z => coeffExt Q a A₀ z i j) =
      Q.piecewise (fun z => a z i j) (fun _ => A₀ i j) := by
    funext z
    by_cases hz : z ∈ Q <;> simp [coeffExt, hz]
  rw [e]
  exact (ha i j).measurable_piecewise continuousOn_const hQ

theorem abs_coeffExt_le {Q : Set (ℝ × (Fin d → ℝ))}
    {a : ℝ × (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {A₀ : Matrix (Fin d) (Fin d) ℝ} {Ka : ℝ}
    (ha : ∀ z ∈ Q, ∀ i j, |a z i j| ≤ Ka) (hA₀ : ∀ i j, |A₀ i j| ≤ Ka) (z : ℝ × (Fin d → ℝ))
    (i j : Fin d) : |coeffExt Q a A₀ z i j| ≤ Ka := by
  by_cases hz : z ∈ Q
  · rw [coeffExt_of_mem A₀ hz]
    exact ha z hz i j
  · simp only [coeffExt, hz, ite_false]
    exact hA₀ i j

/-- **A bounded measurable version of an a.e.-measurable coefficient.** -/
theorem exists_measurable_clamp {α : Type*} [MeasurableSpace α] {μ : Measure α} {Q : Set α}
    (hQ : MeasurableSet Q) {f : α → ℝ} (hf : AEMeasurable f (μ.restrict Q)) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : ∀ z ∈ Q, |f z| ≤ K) :
    ∃ g : α → ℝ, Measurable g ∧ (∀ z, |g z| ≤ K) ∧ ∀ᵐ z ∂(μ.restrict Q), g z = f z := by
  refine ⟨fun z => max (-K) (min K (hf.mk f z)),
    measurable_const.max (measurable_const.min hf.measurable_mk), fun z => ?_, ?_⟩
  · refine abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  · filter_upwards [hf.ae_eq_mk, ae_restrict_mem hQ] with z h1 h2
    rw [← h1]
    obtain ⟨h3, h4⟩ := abs_le.1 (hK z h2)
    rw [min_eq_right h4, max_eq_right h3]

/-- The congruence `Rᵀ A R` of measurable entries is measurable. -/
theorem measurable_congrR {A : ℝ × (Fin d → ℝ) → Fin d → Fin d → ℝ}
    {R : ℝ × (Fin d → ℝ) → Fin d → Fin d → ℝ} (hA : ∀ i j, Measurable fun z => A z i j)
    (hR : ∀ i k, Measurable fun z => R z i k) (k l : Fin d) :
    Measurable fun z => congrR (A z) (R z) k l := by
  simp only [congrR]
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  exact (hA i j).mul ((hR i k).mul (hR j l))

/-- **The two oscillation budgets of `abs_pushA_sub_le`.** -/
theorem exists_osc_split {ε : ℝ} (hε : 0 < ε) {M Ka : ℝ} (hM : 0 ≤ M) (hKa : 0 ≤ Ka) :
    ∃ εa εJ : ℝ, 0 < εa ∧ 0 < εJ ∧ (d : ℝ) * d * (εa * M ^ 2 + 2 * Ka * M * εJ) ≤ ε := by
  set D : ℝ := (d : ℝ) * d
  have hD : 0 ≤ D := by positivity
  set P : ℝ := D * M ^ 2 + 1
  set Q : ℝ := D * (2 * Ka * M) + 1
  have hP : 0 < P := by positivity
  have hQ : 0 < Q := by positivity
  refine ⟨ε / (2 * P), ε / (2 * Q), by positivity, by positivity, ?_⟩
  have h1 : D * (ε / (2 * P) * M ^ 2) ≤ ε / 2 := by
    have e : D * (ε / (2 * P) * M ^ 2) = ε / 2 * (D * M ^ 2 / P) := by
      field_simp
    rw [e]
    have : D * M ^ 2 / P ≤ 1 := (div_le_one hP).2 (by linarith)
    nlinarith
  have h2 : D * (2 * Ka * M * (ε / (2 * Q))) ≤ ε / 2 := by
    have e : D * (2 * Ka * M * (ε / (2 * Q))) = ε / 2 * (D * (2 * Ka * M) / Q) := by
      field_simp
    rw [e]
    have : D * (2 * Ka * M) / Q ≤ 1 := (div_le_one hQ).2 (by linarith)
    nlinarith
  calc D * (ε / (2 * P) * M ^ 2 + 2 * Ka * M * (ε / (2 * Q)))
      = D * (ε / (2 * P) * M ^ 2) + D * (2 * Ka * M * (ε / (2 * Q))) := by ring
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly

end

/-!
## The coefficients of the reverse straightening at the boundary

The reverse straightening (`isW01pZero_straight_bdry_inv`) turns the Robin condition
`D_0U + mU ∈ W̊^{0,1}_p` of a straightened function `U` into the condition
`Σ_i a_i D_i w + (m ∘ Ψ̃′) w ∈ W̊^{0,1}_p` for `w = U ∘ Ψ̃′`, `Ψ̃′(t, y) = (t, Φ̃⁻¹(t, y))`, with
the coefficients `a_i(t, y) = (D_xΦ̃(t, Φ̃⁻¹(t, y)) e_0)_i` (`invRow`, from
`sum_mul_dPhiT_DinvFam_eq`). This section links these coefficients with the normalised coefficients
`(1 + V¹, V′)` of the straightening:

* `invRow` is continuous, bounded by `M` and `K L`-Lipschitz in `y` (for every `C^{1,1}` family
  with onto maps), and so is `m ∘ Ψ̃′` for a continuous, bounded, Lipschitz `m`
  (`continuous_invRow`, `abs_invRow_le`, `abs_invRow_sub_le`, `continuous_comp_invFam`,
  `abs_comp_invFam_sub_le`): these are the hypotheses of the boundary-value lemma
  `isW01pZero_bdryVal_all`.
* For the straightening `Φ̃ = straightenGlob` the boundary points of the straightening cylinder
  are fixed by `Φ̃⁻¹` (`invFam_straightenGlob_bdry`), and there `a = (1 + V¹, V′)`
  (`invRow_straightenGlob_bdry`). Hence the boundary values are
  `â_i = (1 + V¹, V′)_i` and `(m ∘ Ψ̃′)^ = m̂` at every point whose boundary projection lies in
  the cylinder (`bdryVal_invRow_straightenGlob`, `bdryVal_comp_invFam_straightenGlob`).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §8.5 (flattening the boundary).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, §6.7 (oblique derivative problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Topology Set Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
  ReactionDiffusionLib.ParabolicOblique.Flatten
open scoped ENNReal NNReal

section Generic

variable {d : ℕ}

/-- The coefficients of the reverse straightening:
`a_i(t, y) = (D_xΦ(t, Φ(t, ·)⁻¹ y) e_{j₀})_i`. -/
noncomputable def invRow (Φ : ℝ → (Fin d → ℝ) → Fin d → ℝ)
    (DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (j₀ i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : ℝ :=
  DΦ z.1 (invFam Φ z.1 z.2) (Pi.single j₀ 1) i

variable {Φ Φt : ℝ → (Fin d → ℝ) → Fin d → ℝ}
  {DΦ : ℝ → (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} {K L : ℝ≥0} {M H : ℝ}

theorem continuous_invRow (hfam : IsC11Family Φ DΦ Φt K L M H) (hs : ∀ t, (Φ t).Surjective)
    (j₀ i : Fin d) : Continuous (invRow Φ DΦ j₀ i) := by
  have h1 : Continuous fun z : ℝ × (Fin d → ℝ) => DΦ z.1 (invFam Φ z.1 z.2) :=
    hfam.continuous_deriv.comp (continuous_fst.prodMk (hfam.continuous_invFam hs))
  exact (continuous_apply i).comp (h1.clm_apply continuous_const)

theorem abs_invRow_le (hfam : IsC11Family Φ DΦ Φt K L M H) (j₀ i : Fin d)
    (z : ℝ × (Fin d → ℝ)) : |invRow Φ DΦ j₀ i z| ≤ M := by
  set A := DΦ z.1 (invFam Φ z.1 z.2)
  have h1 : ‖A (Pi.single j₀ 1) i‖ ≤ ‖A (Pi.single j₀ 1)‖ := norm_le_pi_norm _ i
  have h2 : ‖A (Pi.single j₀ 1)‖ ≤ ‖A‖ * ‖(Pi.single j₀ 1 : Fin d → ℝ)‖ := A.le_opNorm _
  rw [Pi.norm_single, norm_one, mul_one] at h2
  rw [← Real.norm_eq_abs]
  exact h1.trans (h2.trans (hfam.norm_deriv_le _ _))

theorem abs_invRow_sub_le (hfam : IsC11Family Φ DΦ Φt K L M H) (hs : ∀ t, (Φ t).Surjective)
    (j₀ i : Fin d) (t : ℝ) (x y : Fin d → ℝ) :
    |invRow Φ DΦ j₀ i (t, x) - invRow Φ DΦ j₀ i (t, y)| ≤ K * L * ‖x - y‖ := by
  set B := DΦ t (invFam Φ t x) - DΦ t (invFam Φ t y)
  have e : invRow Φ DΦ j₀ i (t, x) - invRow Φ DΦ j₀ i (t, y) = B (Pi.single j₀ 1) i := by
    simp [invRow, B]
  have h1 : ‖B (Pi.single j₀ 1) i‖ ≤ ‖B (Pi.single j₀ 1)‖ := norm_le_pi_norm _ i
  have h2 : ‖B (Pi.single j₀ 1)‖ ≤ ‖B‖ * ‖(Pi.single j₀ 1 : Fin d → ℝ)‖ := B.le_opNorm _
  rw [Pi.norm_single, norm_one, mul_one] at h2
  have h3 : ‖B‖ ≤ K * ‖invFam Φ t x - invFam Φ t y‖ := by
    have := (hfam.lipschitz_deriv t).dist_le_mul (invFam Φ t x) (invFam Φ t y)
    rwa [dist_eq_norm, dist_eq_norm] at this
  have h4 := hfam.norm_invFam_sub_le hs t x y
  rw [e, ← Real.norm_eq_abs, mul_assoc]
  exact h1.trans (h2.trans (h3.trans (mul_le_mul_of_nonneg_left h4 K.coe_nonneg)))

theorem continuous_comp_invFam (hfam : IsC11Family Φ DΦ Φt K L M H)
    (hs : ∀ t, (Φ t).Surjective) {m : ℝ × (Fin d → ℝ) → ℝ} (hm : Continuous m) :
    Continuous fun z => m (timeMap (invFam Φ) z) :=
  hm.comp (continuous_fst.prodMk (hfam.continuous_invFam hs))

theorem abs_comp_invFam_sub_le (hfam : IsC11Family Φ DΦ Φt K L M H)
    (hs : ∀ t, (Φ t).Surjective) {m : ℝ × (Fin d → ℝ) → ℝ} {Lm : ℝ} (hLm : 0 ≤ Lm)
    (hmL : ∀ t (x y : Fin d → ℝ), |m (t, x) - m (t, y)| ≤ Lm * ‖x - y‖) (t : ℝ)
    (x y : Fin d → ℝ) :
    |m (timeMap (invFam Φ) (t, x)) - m (timeMap (invFam Φ) (t, y))| ≤ Lm * L * ‖x - y‖ := by
  rw [mul_assoc]
  exact (hmL t _ _).trans (mul_le_mul_of_nonneg_left (hfam.norm_invFam_sub_le hs t x y) hLm)

end Generic

section Straighten

variable {n : ℕ} {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

theorem normalVec_update_zero (z : ℝ × (Fin (n + 1) → ℝ)) :
    normalVec V1 V' (z.1, Function.update z.2 0 0) = normalVec V1 V' z := by
  have e : (finToProd n (Function.update z.2 0 0)).2 = (finToProd n z.2).2 := by
    simp [finToProd]
  simp only [normalVec, e]

/-- The inverse of the straightening map fixes the boundary points of its cylinder. -/
theorem invFam_straightenGlob_bdry {r τ t₀ : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin n)) {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt K L M H) {t : ℝ} (ht : |t - t₀| ≤ τ) {x : Fin (n + 1) → ℝ}
    (hx : dist x (finBdry y₀) ≤ r) (hx0 : x 0 = 0) :
    invFam (straightenGlob ψ V1 V' r τ t₀ y₀) t x = x := by
  have h := hfam.invFam_apply t x
  rwa [straightenGlob_bdry_fix hr y₀ ht hx hx0] at h

/-- **At the boundary points of the cylinder the reverse coefficients are `(1 + V¹, V′)`.** -/
theorem invRow_straightenGlob_bdry {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {r τ t₀ : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin n)) {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {KΦ LΦ : ℝ≥0} {MΦ HΦ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt KΦ LΦ MΦ HΦ) {t : ℝ} (ht : |t - t₀| ≤ τ) {x : Fin (n + 1) → ℝ}
    (hx : dist x (finBdry y₀) < r) (hx0 : x 0 = 0) (i : Fin (n + 1)) :
    invRow (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀) 0 i (t, x) =
      normalVec V1 V' (t, x) i := by
  simp only [invRow]
  rw [invFam_straightenGlob_bdry hr y₀ hfam ht hx.le hx0,
    straightenGlobD_bdry_single hV hV' hθ hψ hψc hψ1 hr y₀ ht hx hx0]

/-- **The boundary values of the reverse coefficients** at the points whose boundary projection
lies in the straightening cylinder: `â_i = (1 + V¹, V′)_i`. -/
theorem bdryVal_invRow_straightenGlob {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) {r τ t₀ : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin n)) {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {KΦ LΦ : ℝ≥0} {MΦ HΦ : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt KΦ LΦ MΦ HΦ) {z : ℝ × (Fin (n + 1) → ℝ)} (ht : |z.1 - t₀| ≤ τ)
    (hx : dist (Function.update z.2 0 0) (finBdry y₀) < r) (i : Fin (n + 1)) :
    bdryVal 0 (invRow (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀) 0 i)
      z = normalVec V1 V' z i := by
  simp only [bdryVal]
  rw [invRow_straightenGlob_bdry hV hV' hθ hψ hψc hψ1 hr y₀ hfam ht hx (by simp) i,
    normalVec_update_zero]

/-- The boundary values of `m ∘ Ψ̃′` at the points whose boundary projection lies in the
straightening cylinder: `(m ∘ Ψ̃′)^ = m̂`. -/
theorem bdryVal_comp_invFam_straightenGlob {r τ t₀ : ℝ} (hr : 0 < r)
    (y₀ : EuclideanSpace ℝ (Fin n)) {Φt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {K L : ℝ≥0} {M H : ℝ}
    (hfam : IsC11Family (straightenGlob ψ V1 V' r τ t₀ y₀) (straightenGlobD ψ V1 V' r τ t₀ y₀)
      Φt K L M H) (m : ℝ × (Fin (n + 1) → ℝ) → ℝ) {z : ℝ × (Fin (n + 1) → ℝ)}
    (ht : |z.1 - t₀| ≤ τ) (hx : dist (Function.update z.2 0 0) (finBdry y₀) ≤ r) :
    bdryVal 0 (fun w => m (timeMap (invFam (straightenGlob ψ V1 V' r τ t₀ y₀)) w)) z =
      bdryVal 0 m z := by
  simp only [bdryVal, timeMap]
  rw [invFam_straightenGlob_bdry hr y₀ hfam ht hx (by simp)]

end Straighten

end ReactionDiffusionLib.ParabolicOblique.Assembly

end
