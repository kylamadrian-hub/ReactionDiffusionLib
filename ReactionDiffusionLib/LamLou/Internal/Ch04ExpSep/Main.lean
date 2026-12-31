/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.Comparison
public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.SolHarnack
public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.Linear
public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.SolAlg
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Exponential separation (Lam–Lou, Theorem 4.2.2(3) and Corollary 4.3.3, internal)

`exp_separation`: for the triple `(φ, ψ, H)` of (4.18)–(4.19), given the two-sided bounds
`1/C₁ ≤ φ, ψ ≤ C₁` in `Ω × ℝ` (Theorem 4.2.2(1)), there are `C₂, γ > 0` such that every classical
solution `u` of (4.23) with `u₀ ∈ C(Ω̄)`, `∫_Ω ψ(·, t₀) u₀ = 0` and `|u₀| ≤ M` on `Ω̄` satisfies
`|u(x, t)| ≤ C₂ e^{−γ(t − t₀)} M` on `Ω̄ × (t₀, ∞)`.

Route (the book's §4.2 argument, with the comparison principle by the relative entropy):
1. `comparison_init` (and the same for `−u`): `|u| ≤ C₁ M φ` for `t > t₀`.
2. `contraction`: if `|u(·, s)| ≤ K φ(·, s)` in `Ω`, `s > t₀`, then
   `|u(·, s + 3)| ≤ θ K φ(·, s + 3)` with `θ = 1 − δ < 1`: by `comparison_mid`,
   `v = K φ − u ≥ 0` on `[s, ∞)`; `∫_Ω ψ v = K` (since `∫ ψ u = 0` is conserved and
   `∫ φψ = 1`); the uniform Harnack inequality `sol_harnack` at `t = s + 3` gives
   `K ≤ |Ω| C₁ C_H v(x, t)`, i.e. `v ≥ δ K φ`.
3. Iteration over windows of length `3`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy
open ReactionDiffusionLib.LamLou.Internal.Ch04Decomp

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

section

variable {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ}

/-- **One-sided contraction** over a window of length `3`. -/
theorem contraction_upper (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) {C1 : ℝ} (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1))
    {Ch : ℝ} (hCh : 1 ≤ Ch)
    (hHar : ∀ s₀ : ℝ, ∀ v : E × ℝ → ℝ, ∀ Dv : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) v → ContinuousOn v (closure Ω ×ˢ Ioi s₀) →
      ContinuousOn Dv (closure Ω ×ˢ Ioi s₀) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, divParabolicOp a b v X = c X * v X + H X.2 * v X) →
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀,
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Dv X (EuclideanSpace.single j 1) - b X i * v X) +
          p0 X * v X = 0) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, 0 ≤ v X) →
      ∀ t : ℝ, s₀ + 2 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, v (x, t) ≤ Ch * v (y, t))
    {t₀ : ℝ} {u₀ : E → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω))
    (h0 : (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0) {u : E × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {s K : ℝ} (hs : t₀ < s)
    (hK : 0 ≤ K) (hsK : ∀ y ∈ Ω, u (y, s) ≤ K * φ (y, s)) :
    ∀ x ∈ Ω, u (x, s + 3) ≤
      (1 - 1 / (C1 ^ 2 * Ch * max (volume.real Ω) 1)) * K * φ (x, s + 3) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hφpos := h418.2.2.2.2.1
  have hψpos := h419.2.2.2.2
  set t : ℝ := s + 3 with ht
  have hst : s ≤ t := by linarith
  have ht₀ : t₀ < t := by linarith
  -- `v = K φ − u ≥ 0` on `[s, ∞)`
  have hcmp : ∀ r, s ≤ r → ∀ y ∈ Ω, u (y, r) ≤ K * φ (y, r) := fun r hr =>
    comparison_mid hΩ hA h418 h419 hu hs hsK hr
  obtain ⟨Dv, hv21, hvc, hDvc, hDv, hveq, hvbc⟩ := sub_solution hΩo hA h418 hu K hs.le
  have hvpos : ∀ X ∈ Ω ×ˢ Ioi s, 0 ≤ K * φ X - u X := fun X hX => by
    have := hcmp X.2 (le_of_lt hX.2) X.1 hX.1
    linarith
  have hH := hHar s (fun X => K * φ X - u X) Dv hv21 hvc hDvc hDv hveq hvbc hvpos t
    (by linarith)
  -- `∫_Ω ψ v = K`
  have hφs := continuousOn_slice h418.1.2.1 (mem_univ t)
  have hψs := continuousOn_slice h419.1.2.1 (mem_univ t)
  have hus := continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht₀)
  have hcons : (∫ y in Ω, ψ (y, t) * u (y, t)) = 0 :=
    integral_psi_mul_eq_zero hΩ hA h418 h419 hu (memLp_two_of_continuousOn hΩo hΩb hu₀) h0 t
      ht₀
  have hnorm : (∫ y in Ω, φ (y, t) * ψ (y, t)) = 1 := h419.2.2.2.1 t
  have hi1 : IntegrableOn (fun y => φ (y, t) * ψ (y, t)) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hφs.mul hψs)
  have hi2 : IntegrableOn (fun y => ψ (y, t) * u (y, t)) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hψs.mul hus)
  have hint : (∫ y in Ω, ψ (y, t) * (K * φ (y, t) - u (y, t))) = K := by
    have e : (fun y => ψ (y, t) * (K * φ (y, t) - u (y, t))) =
        fun y => K * (φ (y, t) * ψ (y, t)) - ψ (y, t) * u (y, t) := by
      funext y; ring
    rw [e, integral_sub (hi1.const_mul K) hi2, integral_const_mul, hnorm, hcons]
    ring
  intro x hx
  have hφx := hbd (x, t) ⟨hx, mem_univ _⟩
  have hvx : 0 ≤ K * φ (x, t) - u (x, t) := hvpos (x, t) ⟨hx, show s < t by linarith⟩
  set μ : ℝ := max (volume.real Ω) 1 with hμ
  have hμ1 : 1 ≤ μ := le_max_right _ _
  have hμΩ : volume.real Ω ≤ μ := le_max_left _ _
  have hC10 : 0 < C1 := zero_lt_one.trans hC1
  -- `K ≤ μ C₁ Ch v(x, t)`
  have hKle : K ≤ μ * (C1 * (Ch * (K * φ (x, t) - u (x, t)))) := by
    have hb : IntegrableOn (fun _ : E => C1 * (Ch * (K * φ (x, t) - u (x, t)))) Ω :=
      integrableOn_const (hΩb.measure_lt_top.ne)
    have hint' : IntegrableOn (fun y => ψ (y, t) * (K * φ (y, t) - u (y, t))) Ω :=
      integrableOn_of_continuousOn_closure hΩb (hψs.mul ((continuousOn_const.mul hφs).sub hus))
    calc K = ∫ y in Ω, ψ (y, t) * (K * φ (y, t) - u (y, t)) := hint.symm
      _ ≤ ∫ _y in Ω, C1 * (Ch * (K * φ (x, t) - u (x, t))) := by
          refine setIntegral_mono_on hint' hb hΩo.measurableSet fun y hy => ?_
          have hψy := hbd (y, t) ⟨hy, mem_univ _⟩
          have hvy : 0 ≤ K * φ (y, t) - u (y, t) := hvpos (y, t) ⟨hy, show s < t by linarith⟩
          have hyx := hH y hy x hx
          exact mul_le_mul hψy.2.2 hyx hvy hC10.le
      _ = volume.real Ω * (C1 * (Ch * (K * φ (x, t) - u (x, t)))) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ μ * (C1 * (Ch * (K * φ (x, t) - u (x, t)))) := by
          gcongr
  -- conclusion
  set P : ℝ := C1 ^ 2 * Ch * μ with hP
  have hP0 : 0 < P := by positivity
  have hkey : 1 / P * C1 * (μ * (C1 * (Ch * (K * φ (x, t) - u (x, t))))) =
      K * φ (x, t) - u (x, t) := by
    rw [hP]
    field_simp
  have h1 : 1 / P * K * φ (x, t) ≤ 1 / P * K * C1 :=
    mul_le_mul_of_nonneg_left hφx.1.2 (by positivity)
  have h2 : 1 / P * K * C1 ≤ K * φ (x, t) - u (x, t) := by
    rw [← hkey]
    have := mul_le_mul_of_nonneg_left hKle (show 0 ≤ 1 / P * C1 by positivity)
    linarith
  nlinarith

/-- **Two-sided contraction** over a window of length `3`. -/
theorem contraction (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) {C1 : ℝ} (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1))
    {Ch : ℝ} (hCh : 1 ≤ Ch)
    (hHar : ∀ s₀ : ℝ, ∀ v : E × ℝ → ℝ, ∀ Dv : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) v → ContinuousOn v (closure Ω ×ˢ Ioi s₀) →
      ContinuousOn Dv (closure Ω ×ˢ Ioi s₀) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, divParabolicOp a b v X = c X * v X + H X.2 * v X) →
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀,
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Dv X (EuclideanSpace.single j 1) - b X i * v X) +
          p0 X * v X = 0) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, 0 ≤ v X) →
      ∀ t : ℝ, s₀ + 2 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, v (x, t) ≤ Ch * v (y, t))
    {t₀ : ℝ} {u₀ : E → ℝ} (hu₀ : ContinuousOn u₀ (closure Ω))
    (h0 : (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0) {u : E × ℝ → ℝ}
    (hu : IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u) {s K : ℝ} (hs : t₀ < s)
    (hK : 0 ≤ K) (hsK : ∀ y ∈ Ω, |u (y, s)| ≤ K * φ (y, s)) :
    ∀ x ∈ Ω, |u (x, s + 3)| ≤
      (1 - 1 / (C1 ^ 2 * Ch * max (volume.real Ω) 1)) * K * φ (x, s + 3) := by
  intro x hx
  have h1 := contraction_upper hΩ hA h418 h419 hC1 hbd hCh hHar hu₀ h0 hu hs hK
    (fun y hy => (le_abs_self _).trans (hsK y hy)) x hx
  have h0' : (∫ x in Ω, ψ (x, t₀) * (fun x => -u₀ x) x) = 0 := by
    simp only [mul_neg, integral_neg, h0, neg_zero]
  have h2 := contraction_upper hΩ hA h418 h419 hC1 hbd hCh hHar hu₀.neg h0'
    (neg_isDivClassicalSolutionFrom hu) hs hK
    (fun y hy => (neg_le_abs _).trans (hsK y hy)) x hx
  exact abs_le.2 ⟨by linarith, h1⟩

/-- **Exponential separation** (internal form of Lam–Lou, Theorem 4.2.2(3) and Corollary 4.3.3),
given the bounds of Theorem 4.2.2(1). -/
theorem exp_separation (hΩ : IsSmoothConnectedDomain Ω) (hβ : 0 < β ∧ β < 1)
    (hA : IsCoeffX β Ω a b c p0) (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) (hHb : ∃ M : ℝ, ∀ t, |H t| ≤ M) {C1 : ℝ}
    (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1)) :
    ∃ C2 γ : ℝ, 0 < C2 ∧ 0 < γ ∧ ∀ t₀ t : ℝ, t₀ < t →
      ∀ (u₀ : E → ℝ), ContinuousOn u₀ (closure Ω) →
        (∫ x in Ω, ψ (x, t₀) * u₀ x) = 0 →
      ∀ u : E × ℝ → ℝ, IsDivClassicalSolutionFrom Ω a b c p0 H t₀ u₀ u →
      ∀ M : ℝ, (∀ y ∈ closure Ω, |u₀ y| ≤ M) →
        ∀ x ∈ closure Ω, |u (x, t)| ≤ C2 * Real.exp (-γ * (t - t₀)) * M := by
  obtain ⟨Ch0, -, hHar0⟩ := sol_harnack hΩ hβ hA h418.2.1 hHb
  set Ch : ℝ := max Ch0 1 with hChdef
  have hCh : 1 ≤ Ch := le_max_right _ _
  have hHar : ∀ s₀ : ℝ, ∀ v : E × ℝ → ℝ, ∀ Dv : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) v → ContinuousOn v (closure Ω ×ˢ Ioi s₀) →
      ContinuousOn Dv (closure Ω ×ˢ Ioi s₀) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, divParabolicOp a b v X = c X * v X + H X.2 * v X) →
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀,
        ∑ i, (-inwardUnitNormal Ω X.1) i *
            (∑ j, a X i j * Dv X (EuclideanSpace.single j 1) - b X i * v X) +
          p0 X * v X = 0) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, 0 ≤ v X) →
      ∀ t : ℝ, s₀ + 2 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, v (x, t) ≤ Ch * v (y, t) :=
    fun s₀ v Dv h1 h2 h3 h4 h5 h6 h7 t ht x hx y hy =>
      (hHar0 s₀ v Dv h1 h2 h3 h4 h5 h6 h7 t ht x hx y hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (h7 (y, t) ⟨hy, show s₀ < t by linarith⟩))
  set μ : ℝ := max (volume.real Ω) 1 with hμ
  have hμ1 : 1 ≤ μ := le_max_right _ _
  have hC10 : 0 < C1 := zero_lt_one.trans hC1
  set θ : ℝ := 1 - 1 / (C1 ^ 2 * Ch * μ) with hθdef
  have hP : 1 < C1 ^ 2 * Ch * μ := by
    have h1 : 1 < C1 ^ 2 := by nlinarith
    have h2 : 1 ≤ Ch * μ := by nlinarith
    calc (1 : ℝ) < C1 ^ 2 := h1
      _ ≤ C1 ^ 2 * (Ch * μ) := le_mul_of_one_le_right (by positivity) h2
      _ = C1 ^ 2 * Ch * μ := by ring
  have hθ0 : 0 < θ := by
    rw [hθdef, sub_pos, div_lt_one (by linarith)]
    exact hP
  have hθ1 : θ < 1 := by
    rw [hθdef]
    have : 0 < 1 / (C1 ^ 2 * Ch * μ) := by positivity
    linarith
  have hlog : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  set γ : ℝ := -Real.log θ / 3 with hγdef
  have hγ : 0 < γ := by rw [hγdef]; linarith
  refine ⟨C1 ^ 2 / θ, γ, by positivity, hγ, fun t₀ t ht u₀ hu₀ h0 u hu M hM => ?_⟩
  obtain ⟨y₀, hy₀⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM y₀ (subset_closure hy₀))
  -- iteration over windows of length `3`
  have hiter : ∀ n : ℕ, ∀ r, t₀ + 3 * n < r → ∀ x ∈ Ω,
      |u (x, r)| ≤ θ ^ n * (C1 * M) * φ (x, r) := by
    intro n
    induction n with
    | zero =>
      intro r hr x hx
      simp only [Nat.cast_zero, mul_zero, add_zero] at hr
      simp only [pow_zero, one_mul]
      have hinit : ∀ y ∈ Ω, u₀ y ≤ C1 * M * φ (y, t₀) ∧ -u₀ y ≤ C1 * M * φ (y, t₀) :=
        fun y hy => by
          have hφy := (hbd (y, t₀) ⟨hy, mem_univ _⟩).1.1
          have h1 : 1 ≤ C1 * φ (y, t₀) := by
            rw [div_le_iff₀ hC10] at hφy; linarith
          have h2 : M ≤ C1 * M * φ (y, t₀) := by nlinarith
          have h3 := abs_le.1 (hM y (subset_closure hy))
          constructor <;> linarith [h3.1, h3.2]
      have h1 := comparison_init hΩ hA h418 h419 hu hu₀ (fun y hy => (hinit y hy).1) hr x hx
      have h2 := comparison_init hΩ hA h418 h419 (neg_isDivClassicalSolutionFrom hu) hu₀.neg
        (fun y hy => (hinit y hy).2) hr x hx
      exact abs_le.2 ⟨by linarith, h1⟩
    | succ n ih =>
      intro r hr x hx
      push_cast at hr
      have hs : t₀ + 3 * n < r - 3 := by linarith
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have h := contraction hΩ hA h418 h419 hC1 hbd hCh hHar hu₀ h0 hu (s := r - 3)
        (K := θ ^ n * (C1 * M)) (by linarith)
        (mul_nonneg (pow_nonneg hθ0.le n) (mul_nonneg hC10.le hM0)) (ih (r - 3) hs) x hx
      rw [sub_add_cancel] at h
      calc |u (x, r)| ≤ θ * (θ ^ n * (C1 * M)) * φ (x, r) := h
        _ = θ ^ (n + 1) * (C1 * M) * φ (x, r) := by ring
  -- the number of windows
  set r : ℝ := (t - t₀) / 3 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set n : ℕ := ⌈r⌉₊ - 1 with hndef
  have hceil1 : 1 ≤ ⌈r⌉₊ := Nat.ceil_pos.2 hr0
  have hn : (n : ℝ) = ⌈r⌉₊ - 1 := by rw [hndef, Nat.cast_sub hceil1, Nat.cast_one]
  have hlt : (n : ℝ) < r := by rw [hn]; linarith [Nat.ceil_lt_add_one hr0.le]
  have hge : r - 1 ≤ n := by rw [hn]; linarith [Nat.le_ceil r]
  have hpow : θ ^ n ≤ Real.exp (-γ * (t - t₀)) / θ := by
    have e1 : θ ^ n = Real.exp (n * Real.log θ) := by rw [Real.exp_nat_mul, Real.exp_log hθ0]
    have e2 : Real.exp (-γ * (t - t₀)) / θ = Real.exp (-γ * (t - t₀) - Real.log θ) := by
      rw [Real.exp_sub, Real.exp_log hθ0]
    have e3 : -γ * (t - t₀) = Real.log θ * r := by rw [hγdef, hr]; ring
    rw [e1, e2, e3]
    refine Real.exp_le_exp.2 ?_
    have : (n - (r - 1)) * Real.log θ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hlog.le
    nlinarith
  have hbound : ∀ x ∈ Ω, |u (x, t)| ≤ C1 ^ 2 / θ * Real.exp (-γ * (t - t₀)) * M := by
    intro x hx
    have h1 := hiter n t (by linarith) x hx
    have hφx := (hbd (x, t) ⟨hx, mem_univ _⟩).1.2
    have hCM : 0 ≤ C1 * M := mul_nonneg hC10.le hM0
    calc |u (x, t)| ≤ θ ^ n * (C1 * M) * φ (x, t) := h1
      _ ≤ θ ^ n * (C1 * M) * C1 :=
          mul_le_mul_of_nonneg_left hφx (mul_nonneg (pow_nonneg hθ0.le n) hCM)
      _ ≤ Real.exp (-γ * (t - t₀)) / θ * (C1 * M) * C1 := by gcongr
      _ = C1 ^ 2 / θ * Real.exp (-γ * (t - t₀)) * M := by ring
  exact abs_le_on_closure (continuousOn_slice hu.1.2.1 (show t ∈ Ioi t₀ from ht)) hbound

end

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
