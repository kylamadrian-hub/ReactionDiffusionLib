/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Hopf.StrongMaxZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.Reduction

/-!
# Weak maximum principle for cooperative parabolic systems (internal)

Lam–Lou, Theorem 3.1.4 (p. 60), for generalized subsolutions of
`(u_k)_t + L_k u_k ≤ ∑_ℓ c_{kℓ} u_ℓ` in `Ω_T`, `B_k u_k ≤ 0` on `SΩ_T`, `u_k(·, 0) ≤ 0`, with
`c_{kℓ} ≥ 0` (`k ≠ ℓ`). Only a bound `|c_{kℓ}| ≤ Λ` in `Ω_T` is used (no continuity), which is
what the comparison principle (Theorem 3.1.5) needs.

Proof, following the book: with `M = KΛ + 1` and `ε > 0`, `v_k = u_k − ε e^{Mt}` satisfies
`(v_k)_t + L_k v_k + Λ v_k ≤ ∑_{ℓ ≠ k} c_{kℓ} v_ℓ + (c_{kk} + Λ) v_k + ε e^{Mt} (∑_ℓ c_{kℓ} − M)`.
If some `v_k` became nonnegative, let `t₀` be the first time at which this happens (compactness).
On `Ω̄ × [0, t₀]` all `v_ℓ ≤ 0`, so the component `v_{k₀}` vanishing at time `t₀` is a generalized
subsolution of the scalar problem `v_t + L_{k₀} v + Λ v ≤ 0`, `B_{k₀} v ≤ 0`, `v(·, 0) ≤ −ε`, and
the scalar strong maximum principle (Theorem 1.1.9(2)) gives `v_{k₀} ≡ 0` on `Ω̄ × (0, t₀]`,
contradicting `v_{k₀}(·, 0) ≤ −ε`. Letting `ε → 0` gives `u_k ≤ 0`.

## Main statements

The lemmas of this module (restriction of the setting, the exponential barrier) are the steps
of the proof above; Theorem 3.1.4 itself is assembled from them with the material of Chapter 3.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 60–61; Theorem 1.1.9, p. 8.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

open Set Filter Topology ReactionDiffusionLib.LamLou TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N K : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The standing oblique setting restricts to a shorter time interval, with any zeroth-order
coefficient continuous there. -/
theorem setting_restrict {Ω : Set E} {T t₀ : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c c' p0 : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (ht₀ : 0 < t₀) (ht₀T : t₀ ≤ T) (hc' : ContinuousOn c' (closure Ω ×ˢ Icc 0 t₀)) :
    IsParabolicObliqueSetting Ω t₀ a b c' p p0 := by
  obtain ⟨⟨hΩ, -, ha, hb, -, lam0, hlam0, hell⟩, hobl, hp0⟩ := hset
  have hK : closure Ω ×ˢ Icc 0 t₀ ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_rfl (Icc_subset_Icc_right ht₀T)
  have hF : frontier Ω ×ˢ Icc 0 t₀ ⊆ frontier Ω ×ˢ Icc 0 T :=
    prod_mono subset_rfl (Icc_subset_Icc_right ht₀T)
  exact ⟨⟨hΩ, ht₀, ha.mono hK, hb.mono hK, hc', lam0, hlam0, fun X hX =>
    hell X ⟨hX.1, hX.2.1, hX.2.2.trans ht₀T⟩⟩, fun X hX => hobl X (hF hX),
    fun X hX => hp0 X (hF hX)⟩

/-- The operator on a function of time only. -/
theorem parabolicOp_time_fn (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (c : E × ℝ → ℝ) (g : ℝ → ℝ) (X : E × ℝ) :
    parabolicOp a b c (fun Y => g Y.2) X = deriv g X.2 - c X * g X.2 := by
  simp [parabolicOp_apply']

/-- The exponential barrier `ε e^{Mt}` as a function of time. -/
theorem contDiff_expBarrier (ε M : ℝ) : ContDiff ℝ 2 (fun t : ℝ => ε * Real.exp (M * t)) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

theorem deriv_expBarrier (ε M t : ℝ) :
    deriv (fun t : ℝ => ε * Real.exp (M * t)) t = M * (ε * Real.exp (M * t)) := by
  have h := (((hasDerivAt_id t).const_mul M).exp).const_mul ε
  simp only [mul_one, id] at h
  rw [h.deriv]
  ring

/-- **Interior inequality for `v_k = u_k − ε e^{Mt}`.** On a set `S'` where all `v_ℓ ≤ 0`,
`|c_{kℓ}| ≤ Λ`, `c_{kℓ} ≥ 0` (`ℓ ≠ k`) and `KΛ < M`, `v_k` is a generalized subsolution of
`v_t + L_k v + Λ v ≤ 0`. -/
theorem genSub_sub_expBarrier {S S' : Set (E × ℝ)} (hS' : S' ⊆ S)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
    {C : E × ℝ → Matrix (Fin K) (Fin K) ℝ} {u : Fin K → E × ℝ → ℝ} (k : Fin K) {ε M Λ : ℝ}
    (hε : 0 < ε) (hM : K * Λ < M) (hCb : ∀ l, ∀ X ∈ S', |C X k l| ≤ Λ)
    (hcoop : ∀ l, l ≠ k → ∀ X ∈ S', 0 ≤ C X k l)
    (hv : ∀ l, ∀ X ∈ S', u l X - ε * Real.exp (M * X.2) ≤ 0)
    (hu : IsParabolicGenSubsolution S a b (fun _ => 0) (fun X _ _ => ∑ l, C X k l * u l X)
      (u k)) :
    IsParabolicGenSubsolution S' a b (fun _ => -Λ) (fun _ _ _ => 0)
      (fun X => u k X - ε * Real.exp (M * X.2)) := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hu X₀ (hS' hX₀)
  set g : ℝ → ℝ := fun t => ε * Real.exp (M * t) with hg
  have hψ : IsC21On V (fun X => g X.2) := isC21On_comp_snd (IsC21On.isOpen hθ)
    (contDiff_expBarrier ε M)
  refine ⟨V, hX₀V, fun X => θ X - g X.2, IsC21On.sub hθ hψ,
    fun X hX => sub_le_sub_right (hle X ⟨hX.1, hS' hX.2⟩) _, by simp only [heq, hg], ?_⟩
  have h1 := parabolicOp_add_c a b (fun _ => 0) (fun _ => -Λ) (fun X => θ X - g X.2) X₀
  simp only [zero_add] at h1
  rw [h1, parabolicOp_sub hθ hψ hX₀V, parabolicOp_time_fn, deriv_expBarrier, heq]
  simp only at hineq ⊢
  -- the linear algebra
  set e := g X₀.2 with he
  have hepos : 0 < e := mul_pos hε (Real.exp_pos _)
  have hsplit : ∑ l, C X₀ k l * u l X₀ =
      ∑ l, C X₀ k l * (u l X₀ - e) + e * ∑ l, C X₀ k l := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => by ring
  have hdiag := sum_sub_diag_nonpos k (fun l => C X₀ k l) (fun l => u l X₀ - e)
    (fun l hl => hcoop l hl X₀ hX₀) (fun l => hv l X₀ hX₀)
  have hrow : ∑ l, C X₀ k l ≤ K * Λ := by
    calc ∑ l, C X₀ k l ≤ ∑ _l : Fin K, Λ :=
          Finset.sum_le_sum fun l _ => (le_abs_self _).trans (hCb l X₀ hX₀)
      _ = K * Λ := by simp
  have hkk : 0 ≤ C X₀ k k + Λ := by
    have := neg_abs_le (C X₀ k k)
    linarith [hCb k X₀ hX₀]
  have hvk := hv k X₀ hX₀
  have h2 : (C X₀ k k + Λ) * (u k X₀ - e) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hkk hvk
  have h3 : e * (∑ l, C X₀ k l - M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hepos.le (by linarith)
  nlinarith

/-- **Boundary inequality for `v_k = u_k − ε e^{Mt}`** (`p⁰ ≥ 0`). -/
theorem genBdySub_sub_expBarrier {Γ Γ' R R' : Set (E × ℝ)} (hΓ : Γ' ⊆ Γ) (hR : R' ⊆ R)
    {p : E × ℝ → E} {p0 : E × ℝ → ℝ} {u : E × ℝ → ℝ} {ε M : ℝ} (hε : 0 < ε)
    (hp0 : ∀ X ∈ Γ', 0 ≤ p0 X)
    (hB : IsParabolicGenBoundarySubsolution Γ R p p0 (fun _ => 0) u) :
    IsParabolicGenBoundarySubsolution Γ' R' p p0 (fun _ => 0)
      (fun X => u X - ε * Real.exp (M * X.2)) := by
  intro X₀ hX₀
  obtain ⟨V, hX₀V, θ, hθ, hle, heq, hineq⟩ := hB X₀ (hΓ hX₀)
  refine ⟨V, hX₀V, fun X => θ X - ε * Real.exp (M * X.2),
    IsC21On.sub hθ (isC21On_comp_snd (IsC21On.isOpen hθ) (contDiff_expBarrier ε M)),
    fun X hX => sub_le_sub_right (hle X ⟨hX.1, hR hX.2⟩) _, by simp only [heq], ?_⟩
  simp only at hineq ⊢
  rw [fderiv_sub_const]
  have hpos : 0 ≤ p0 X₀ * (ε * Real.exp (M * X₀.2)) :=
    mul_nonneg (hp0 X₀ hX₀) (mul_pos hε (Real.exp_pos _)).le
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
