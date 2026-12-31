/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Adj.HasDeriv
public import ReactionDiffusionLib.LamLou.Internal.Ch04Adj.Poincare
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import ReactionDiffusionLib.LamLou.Internal.Ch04Entropy.Calculus

/-!
# Uniqueness of the adjoint bundle

For `(φ, H)` of (4.18) and two adjoint bundles `ψ`, `v` of (4.19) for the same `(φ, H)`, with the
bounds `1/C₁ ≤ φ, ψ ≤ C₁` and `v ≤ C₁` in `Ω × ℝ` (Theorem 4.2.2(1)), `v = ψ` on `Ω̄ × ℝ`.

Route: the relative entropy `E(t) = ∫_Ω φψ(v/ψ − 1)²` of the two adjoint solutions has derivative
`D(t) = 2∫_Ω φψ a^{ij}∂_i(v/ψ)∂_j(v/ψ) ≥ 0` (`adj_entropy_hasDerivAt`, the time-reversed
Lemma 4.3.1). Since `∫_Ω φψ(v/ψ − 1) = ∫_Ω φv − ∫_Ω φψ = 0`, the Poincaré–Wirtinger inequality,
the bounds and the ellipticity (4.17) give `E ≤ K D` (`adj_entropy_le_dissipation`). Then
`t ↦ E(t)e^{−t/K}` is nondecreasing, and `E` is bounded, so `E(t) ≤ B e^{(t − T)/K} → 0` as
`T → ∞`: `E ≡ 0`, i.e. `v = ψ`. No sign of `p⁰` and no Harnack inequality for the adjoint problem
are used beyond the bounds.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch04Adj.adj_entropy_le_dissipation`
* `ReactionDiffusionLib.LamLou.Internal.Ch04Adj.adj_unique`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Adj

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch04Entropy

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem contDiff_sqG : ContDiff ℝ 2 fun s : ℝ => (s - 1) ^ 2 :=
  (contDiff_id.sub contDiff_const).pow 2

theorem deriv_deriv_sqG : deriv (deriv fun s : ℝ => (s - 1) ^ 2) = fun _ => 2 := by
  have h1 : deriv (fun s : ℝ => (s - 1) ^ 2) = fun s => 2 * (s - 1) := by
    funext s
    have := ((hasDerivAt_id' s).sub_const 1).pow 2
    exact this.deriv.trans (by norm_num)
  rw [h1]
  funext s
  have := ((hasDerivAt_id' s).sub_const 1).const_mul 2
  rw [this.deriv]
  norm_num

variable {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ ψ v : E × ℝ → ℝ} {H : ℝ → ℝ}

/-- **Entropy–dissipation inequality** for two adjoint bundles: `E(t) ≤ K D(t)`. -/
theorem adj_entropy_le_dissipation (hΩ : IsSmoothConnectedDomain Ω)
    (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hv : IsDivAdjointBundle Ω a b c p0 φ H v) {C1 : ℝ} (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1)) :
    ∃ K : ℝ, 0 < K ∧ ∀ t : ℝ,
      (∫ x in Ω, φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2) ≤
        K * ∫ x in Ω, φ (x, t) * ψ (x, t) * 2 * ∑ i, ∑ j, a (x, t) i j *
          fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
          fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hC10 : 0 < C1 := zero_lt_one.trans hC1
  obtain ⟨CP, hCP, hP⟩ := exists_poincare_c1 hΩ
  obtain ⟨ha1, -, -, -, -, -, Λ, hΛ, hell⟩ := hA
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  refine ⟨C1 ^ 4 * CP * Λ / 2 + 1, by positivity, fun t => ?_⟩
  obtain ⟨hφC21, -, -, -, -, -⟩ := h418
  obtain ⟨hψC21, -, ⟨Dψ, hDψc, hDψ, -⟩, hψnorm, hψpos⟩ := h419
  obtain ⟨hvC21, -, ⟨Dv, hDvc, hDv, -⟩, hvnorm, -⟩ := hv
  have htU : t ∈ (univ : Set ℝ) := mem_univ t
  have hψne : ∀ y ∈ closure Ω, ψ (y, t) ≠ 0 := fun y hy => (hψpos (y, t) ⟨hy, htU⟩).ne'
  have hφsc : ContinuousOn (fun y => φ (y, t)) (closure Ω) := continuousOn_slice hφC21.2.1 htU
  have hψsc : ContinuousOn (fun y => ψ (y, t)) (closure Ω) := continuousOn_slice hψC21.2.1 htU
  have hvsc : ContinuousOn (fun y => v (y, t)) (closure Ω) := continuousOn_slice hvC21.2.1 htU
  have hDψsc : ContinuousOn (fun y => Dψ (y, t)) (closure Ω) := continuousOn_slice hDψc htU
  have hDvsc : ContinuousOn (fun y => Dv (y, t)) (closure Ω) := continuousOn_slice hDvc htU
  set ws : E → ℝ := fun y => v (y, t) / ψ (y, t) with hws
  have hwc : ContinuousOn ws (closure Ω) := hvsc.div hψsc hψne
  set Dw : E → E →L[ℝ] ℝ := fun y => (ψ (y, t))⁻¹ • (Dv (y, t) - ws y • Dψ (y, t)) with hDw
  have hDwc : ContinuousOn Dw (closure Ω) :=
    (hψsc.inv₀ hψne).smul (hDvsc.sub (hwc.smul hDψsc))
  have hw1 : ContDiffOn ℝ 1 ws Ω :=
    (IsC21On.contDiffOn_slice hvC21.1 htU).div (IsC21On.contDiffOn_slice hψC21.1 htU)
      fun y hy => hψne y (subset_closure hy)
  have hDweq : ∀ x ∈ Ω, fderiv ℝ ws x = Dw x := by
    intro x hx
    have hψd : HasFDerivAt (fun y => ψ (y, t)) (Dψ (x, t)) x := hDψ (x, t) ⟨hx, htU⟩
    have hvd : HasFDerivAt (fun y => v (y, t)) (Dv (x, t)) x := hDv (x, t) ⟨hx, htU⟩
    have hwd : DifferentiableAt ℝ ws x :=
      (hw1.contDiffAt (hΩo.mem_nhds hx)).differentiableAt one_ne_zero
    have hm := hwd.hasFDerivAt.mul hψd
    have hev : (fun y => v (y, t)) =ᶠ[𝓝 x] fun y => ws y * ψ (y, t) := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact (div_mul_cancel₀ _ (hψne y (subset_closure hy))).symm
    have hu := (hm.congr_of_eventuallyEq hev).unique hvd
    have hne := hψne x (subset_closure hx)
    ext u
    have h2 := congrArg (fun L : E →L[ℝ] ℝ => L u) hu
    simp only [add_apply, smul_apply, smul_eq_mul] at h2
    simp only [hDw, smul_apply, sub_apply, smul_eq_mul]
    field_simp
    linarith
  -- integrands
  have hI : ∀ {f : E → ℝ}, ContinuousOn f (closure Ω) → IntegrableOn f Ω := fun hf =>
    integrableOn_of_continuousOn_closure hΩb hf
  set m : E → ℝ := fun y => φ (y, t) * ψ (y, t) with hm
  have hmc : ContinuousOn m (closure Ω) := hφsc.mul hψsc
  have hmle : ∀ x ∈ Ω, m x ≤ C1 ^ 2 := fun x hx => by
    obtain ⟨⟨-, h1⟩, ⟨h2, h3⟩⟩ := hbd (x, t) ⟨hx, htU⟩
    have : 0 < ψ (x, t) := hψpos (x, t) ⟨subset_closure hx, htU⟩
    calc m x ≤ C1 * C1 := mul_le_mul h1 h3 this.le hC10.le
      _ = C1 ^ 2 := by ring
  have hmge : ∀ x ∈ Ω, 1 ≤ C1 ^ 2 * m x := fun x hx => by
    obtain ⟨⟨h0, -⟩, ⟨h2, -⟩⟩ := hbd (x, t) ⟨hx, htU⟩
    have h4 : 1 / C1 * (1 / C1) ≤ φ (x, t) * ψ (x, t) :=
      mul_le_mul h0 h2 (by positivity) (le_trans (by positivity) h0)
    have h5 : C1 ^ 2 * (1 / C1 * (1 / C1)) = 1 := by field_simp
    calc (1 : ℝ) = C1 ^ 2 * (1 / C1 * (1 / C1)) := h5.symm
      _ ≤ C1 ^ 2 * m x := mul_le_mul_of_nonneg_left h4 (by positivity)
  set q : E → ℝ := fun y => ∑ i, ∑ j, a (y, t) i j * Dw y (EuclideanSpace.single i 1) *
    Dw y (EuclideanSpace.single j 1) with hq
  set g : E → ℝ := fun y => ∑ i, (Dw y (EuclideanSpace.single i 1)) ^ 2 with hg
  have hgq : ∀ x ∈ Ω, g x ≤ Λ * q x ∧ 0 ≤ q x := fun x hx => by
    set ξ : E := WithLp.toLp 2 fun i => Dw x (EuclideanSpace.single i 1)
    have hξ : ∀ i, ξ i = Dw x (EuclideanSpace.single i 1) := fun i => PiLp.toLp_apply _ _ _ _
    have hn : ‖ξ‖ ^ 2 = g x := by
      rw [EuclideanSpace.real_norm_sq_eq]
    have h1 := (hell (x, t) ⟨hx, htU⟩ ξ).1
    simp only [hξ] at h1
    rw [hn] at h1
    have hg0 : 0 ≤ g x := Finset.sum_nonneg fun i _ => sq_nonneg _
    refine ⟨?_, le_trans (by positivity) h1⟩
    have := mul_le_mul_of_nonneg_left h1 hΛ0.le
    calc g x = Λ * (1 / Λ * g x) := by field_simp
      _ ≤ Λ * q x := this
  have hqc : ContinuousOn q (closure Ω) := by
    have haS : ∀ i j, ContinuousOn (fun y => a (y, t) i j) (closure Ω) := fun i j =>
      (IsParabolicHolderOnePlus.slice (ha1 i j) hΩo htU).1
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((haS i j).mul (hDwc.clm_apply continuousOn_const)).mul (hDwc.clm_apply continuousOn_const)
  have hgc : ContinuousOn g (closure Ω) :=
    continuousOn_finsetSum _ fun i _ => (hDwc.clm_apply continuousOn_const).pow 2
  have hm0 : ∀ x ∈ Ω, 0 ≤ m x := fun x hx => by
    have h1 := (hbd (x, t) ⟨hx, htU⟩).1.1
    have h2 := hψpos (x, t) ⟨subset_closure hx, htU⟩
    have h3 : 0 < φ (x, t) := lt_of_lt_of_le (by positivity) h1
    exact (mul_pos h3 h2).le
  -- the dissipation in terms of the fields
  have hDis : (∫ x in Ω, φ (x, t) * ψ (x, t) * 2 * ∑ i, ∑ j, a (x, t) i j *
      fderiv ℝ ws x (EuclideanSpace.single i 1) * fderiv ℝ ws x (EuclideanSpace.single j 1)) =
      2 * ∫ x in Ω, m x * q x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
    simp only [hDweq x hx, hm, hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  -- mean zero
  have hmean : ∫ x in Ω, m x * (ws x - 1) = 0 := by
    have h1 : ∫ x in Ω, m x * (ws x - 1) =
        ∫ x in Ω, (φ (x, t) * v (x, t) - φ (x, t) * ψ (x, t)) :=
      setIntegral_congr_fun hΩo.measurableSet fun x hx => by
        have hne := hψne x (subset_closure hx)
        simp only [hm, hws]
        field_simp
    have Iv : IntegrableOn (fun x => φ (x, t) * v (x, t)) Ω := hI (hφsc.mul hvsc)
    have Iψ : IntegrableOn (fun x => φ (x, t) * ψ (x, t)) Ω := hI (hφsc.mul hψsc)
    rw [h1, integral_sub Iv Iψ, hvnorm t, hψnorm t, sub_self]
  have hm1 : ∫ x in Ω, m x = 1 := hψnorm t
  -- Poincaré
  have hPt := hP ws Dw hw1 hwc hDwc hDweq
  set α : ℝ := ⨍ y in Ω, ws y with hα
  have hsplit :
      ∫ x in Ω, m x * (ws x - α) ^ 2 = (∫ x in Ω, m x * (ws x - 1) ^ 2) + (1 - α) ^ 2 := by
    have hpt : ∀ x, m x * (ws x - α) ^ 2 =
        m x * (ws x - 1) ^ 2 + (2 * (1 - α) * (m x * (ws x - 1)) + (1 - α) ^ 2 * m x) :=
      fun x => by ring
    have I1 : IntegrableOn (fun x => m x * (ws x - 1) ^ 2) Ω :=
      hI (hmc.mul ((hwc.sub continuousOn_const).pow 2))
    have I2 : IntegrableOn (fun x => 2 * (1 - α) * (m x * (ws x - 1))) Ω :=
      hI (continuousOn_const.mul (hmc.mul (hwc.sub continuousOn_const)))
    have I3 : IntegrableOn (fun x => (1 - α) ^ 2 * m x) Ω := hI (continuousOn_const.mul hmc)
    have I23 : IntegrableOn
        (fun x => 2 * (1 - α) * (m x * (ws x - 1)) + (1 - α) ^ 2 * m x) Ω := I2.add I3
    rw [integral_congr_ae (ae_of_all _ hpt), integral_add I1 I23, integral_add I2 I3,
      integral_const_mul, integral_const_mul, hmean, hm1]
    ring
  have hd : ∫ x in Ω, m x * (ws x - α) ^ 2 ≤ C1 ^ 2 * ∫ x in Ω, (ws x - α) ^ 2 := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hI (hmc.mul ((hwc.sub continuousOn_const).pow 2)))
      (hI (continuousOn_const.mul ((hwc.sub continuousOn_const).pow 2))) hΩo.measurableSet
      fun x hx => mul_le_mul_of_nonneg_right (hmle x hx) (sq_nonneg _)
  have hf : ∫ x in Ω, g x ≤ Λ * C1 ^ 2 * ∫ x in Ω, m x * q x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hI hgc) (hI (continuousOn_const.mul (hmc.mul hqc)))
      hΩo.measurableSet fun x hx => ?_
    obtain ⟨h1, h2⟩ := hgq x hx
    have h3 := mul_le_mul_of_nonneg_right (hmge x hx) h2
    calc g x ≤ Λ * q x := h1
      _ ≤ Λ * (C1 ^ 2 * m x * q x) := mul_le_mul_of_nonneg_left (by linarith) hΛ0.le
      _ = Λ * C1 ^ 2 * (m x * q x) := by ring
  have hDnn : 0 ≤ ∫ x in Ω, m x * q x :=
    setIntegral_nonneg hΩo.measurableSet fun x hx => mul_nonneg (hm0 x hx) (hgq x hx).2
  rw [hDis]
  calc (∫ x in Ω, φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2)
      = ∫ x in Ω, m x * (ws x - 1) ^ 2 := rfl
    _ ≤ ∫ x in Ω, m x * (ws x - α) ^ 2 := by rw [hsplit]; nlinarith [sq_nonneg (1 - α)]
    _ ≤ C1 ^ 2 * ∫ x in Ω, (ws x - α) ^ 2 := hd
    _ ≤ C1 ^ 2 * (CP * ∫ x in Ω, g x) := mul_le_mul_of_nonneg_left hPt (by positivity)
    _ ≤ C1 ^ 2 * (CP * (Λ * C1 ^ 2 * ∫ x in Ω, m x * q x)) := by gcongr
    _ = C1 ^ 4 * CP * Λ / 2 * (2 * ∫ x in Ω, m x * q x) := by ring
    _ ≤ (C1 ^ 4 * CP * Λ / 2 + 1) * (2 * ∫ x in Ω, m x * q x) := by nlinarith

/-- **Uniqueness of the adjoint bundle**: two adjoint bundles of the same `(φ, H)` with the bounds
of Theorem 4.2.2(1) coincide on `Ω̄ × ℝ`. -/
theorem adj_unique (hΩ : IsSmoothConnectedDomain Ω) (hA : IsCoeffX β Ω a b c p0)
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ)
    (hv : IsDivAdjointBundle Ω a b c p0 φ H v) {C1 : ℝ} (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1))
    (hvb : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), v X ≤ C1) :
    ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), v X = ψ X := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hC10 : 0 < C1 := zero_lt_one.trans hC1
  obtain ⟨K, hK, hle⟩ := adj_entropy_le_dissipation hΩ hA h418 h419 hv hC1 hbd
  have hφC := h418.1.2.1
  have hψC := h419.1.2.1
  have hvC := hv.1.2.1
  have hψpos := h419.2.2.2.2
  have hvpos := hv.2.2.2.2
  set Ent : ℝ → ℝ := fun s => ∫ x in Ω, φ (x, s) * ψ (x, s) * (v (x, s) / ψ (x, s) - 1) ^ 2
    with hEnt
  set Dis : ℝ → ℝ := fun t => ∫ x in Ω, φ (x, t) * ψ (x, t) * 2 * ∑ i, ∑ j, a (x, t) i j *
    fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single i 1) *
    fderiv ℝ (fun y => v (y, t) / ψ (y, t)) x (EuclideanSpace.single j 1) with hDis
  have hle' : ∀ t, Ent t ≤ K * Dis t := hle
  have hder : ∀ t, HasDerivAt Ent (Dis t) t := fun t => by
    have h := adj_entropy_hasDerivAt hΩ hA h418 h419 hv contDiff_sqG t
    simp only [deriv_deriv_sqG] at h
    exact h
  -- the integrand at time `t`
  have hFc : ∀ t, ContinuousOn
      (fun x => φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2) (closure Ω) := fun t =>
    ((continuousOn_slice hφC (mem_univ t)).mul (continuousOn_slice hψC (mem_univ t))).mul
      ((((continuousOn_slice hvC (mem_univ t)).div (continuousOn_slice hψC (mem_univ t))
        fun y hy => (hψpos (y, t) ⟨hy, mem_univ _⟩).ne').sub continuousOn_const).pow 2)
  have hF0 : ∀ t, ∀ x ∈ Ω, 0 ≤ φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2 :=
    fun t x hx => by
      have h1 := (hbd (x, t) ⟨hx, mem_univ _⟩).1.1
      have h2 := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
      have h3 : 0 < φ (x, t) := lt_of_lt_of_le (by positivity) h1
      positivity
  -- `E` is bounded
  have hB : ∀ t, Ent t ≤ ∫ _ in Ω, C1 ^ 4 := fun t => by
    refine setIntegral_mono_on (integrableOn_of_continuousOn_closure hΩb (hFc t))
      (integrableOn_of_continuousOn_closure hΩb continuousOn_const) hΩo.measurableSet
      fun x hx => ?_
    obtain ⟨⟨-, hφ1⟩, ⟨hψ0, hψ1⟩⟩ := hbd (x, t) ⟨hx, mem_univ _⟩
    have hv1 := hvb (x, t) ⟨hx, mem_univ _⟩
    have hψp := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hvp := hvpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hφp : 0 < φ (x, t) := lt_of_lt_of_le (by positivity) (hbd (x, t) ⟨hx, mem_univ _⟩).1.1
    have e : φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2 =
        φ (x, t) * (v (x, t) - ψ (x, t)) ^ 2 / ψ (x, t) := by
      field_simp
    have hsq : (v (x, t) - ψ (x, t)) ^ 2 ≤ C1 ^ 2 := sq_le_sq' (by linarith) (by linarith)
    have h1 : 1 ≤ ψ (x, t) * C1 := (div_le_iff₀ hC10).1 hψ0
    rw [e, div_le_iff₀ hψp]
    calc φ (x, t) * (v (x, t) - ψ (x, t)) ^ 2 ≤ C1 * C1 ^ 2 :=
          mul_le_mul hφ1 hsq (sq_nonneg _) hC10.le
      _ = C1 ^ 3 * 1 := by ring
      _ ≤ C1 ^ 3 * (ψ (x, t) * C1) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = C1 ^ 4 * ψ (x, t) := by ring
  set B : ℝ := ∫ _ in Ω, C1 ^ 4 with hBdef
  -- `t ↦ E(t) e^{−t/K}` is nondecreasing
  set f : ℝ → ℝ := fun s => Ent s * Real.exp (-s / K) with hf
  have hfd : ∀ t, HasDerivAt f (Dis t * Real.exp (-t / K) +
      Ent t * (Real.exp (-t / K) * (-1 / K))) t := fun t =>
    (hder t).mul (((hasDerivAt_id' t).neg.div_const K).exp)
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t => (hfd t).differentiableAt) fun t => ?_
    rw [(hfd t).deriv]
    have he := Real.exp_pos (-t / K)
    have h2 : Ent t / K ≤ Dis t := by
      rw [div_le_iff₀ hK]
      linarith [hle' t]
    have : Dis t * Real.exp (-t / K) + Ent t * (Real.exp (-t / K) * (-1 / K)) =
        Real.exp (-t / K) * (Dis t - Ent t / K) := by ring
    rw [this]
    exact mul_nonneg he.le (by linarith)
  have hlim : Tendsto (fun T : ℝ => B * Real.exp (-T / K)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => -T / K) atTop atBot :=
      tendsto_neg_atTop_atBot.atBot_div_const hK
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul B
  have hEnt0 : ∀ t, Ent t ≤ 0 := fun t => by
    have key : ∀ T, t ≤ T → f t ≤ B * Real.exp (-T / K) := fun T hT =>
      (hmono hT).trans (mul_le_mul_of_nonneg_right (hB T) (Real.exp_pos _).le)
    have hft : f t ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop t).mono key)
    rcases le_or_gt (Ent t) 0 with h | h
    · exact h
    · exact absurd hft (not_le.2 (mul_pos h (Real.exp_pos (-t / K))))
  -- conclusion
  have hΩeq : ∀ t, ∀ x ∈ Ω, v (x, t) = ψ (x, t) := by
    intro t
    have hEq : Ent t = 0 := le_antisymm (hEnt0 t) (setIntegral_nonneg hΩo.measurableSet (hF0 t))
    have hnn : 0 ≤ᵐ[volume.restrict Ω]
        fun x => φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2 := by
      rw [EventuallyLE, ae_restrict_iff' hΩo.measurableSet]
      exact Eventually.of_forall fun x hx => hF0 t x hx
    have hae := (integral_eq_zero_iff_of_nonneg_ae hnn
      (integrableOn_of_continuousOn_closure hΩb (hFc t))).mp hEq
    have hon := Measure.eqOn_open_of_ae_eq hae hΩo ((hFc t).mono subset_closure)
      continuousOn_const
    intro x hx
    have h0 : φ (x, t) * ψ (x, t) * (v (x, t) / ψ (x, t) - 1) ^ 2 = 0 := hon hx
    have hψx := hψpos (x, t) ⟨subset_closure hx, mem_univ _⟩
    have hφx : 0 < φ (x, t) :=
      lt_of_lt_of_le (by positivity) (hbd (x, t) ⟨hx, mem_univ _⟩).1.1
    have h1 : (v (x, t) / ψ (x, t) - 1) ^ 2 = 0 := by
      rcases mul_eq_zero.mp h0 with h | h
      · exact absurd h (mul_pos hφx hψx).ne'
      · exact h
    have h2 : v (x, t) / ψ (x, t) = 1 := by nlinarith [sq_nonneg (v (x, t) / ψ (x, t) - 1)]
    rw [div_eq_one_iff_eq hψx.ne'] at h2
    exact h2
  intro X hX
  have h := Set.EqOn.of_subset_closure (hΩeq X.2) (continuousOn_slice hvC (mem_univ X.2))
    (continuousOn_slice hψC (mem_univ X.2)) subset_closure subset_rfl hX.1
  exact h

end ReactionDiffusionLib.LamLou.Internal.Ch04Adj

end
