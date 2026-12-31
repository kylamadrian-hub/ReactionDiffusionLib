/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.DerivD
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.FreqBranch
import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.Rem2215Le

/-!
# The derivative of the principal eigenvalue in the frequency (internal)

Lam–Lou, §2.2.4 (Theorem 2.2.13). For the period-`1` form of the frequency problem, diffusion
`τ⁻¹`, potential `τ⁻¹ c`, principal eigenvalue `Λ(τ)` (`Λ(τ) = τ⁻¹ λ(τ)`, `Ch02Freq`):
`Λ'(τ₀) = (∫∫ c φ ψ − ∫∫ ∇φ · ∇ψ) / (τ₀² ∫∫ φ ψ)` (`hasDerivAt_Lam_adj`), with `φ > 0` the
principal eigenfunction and `ψ > 0` the adjoint eigenfunction at `τ₀` (diffusion `τ₀⁻¹`,
potential `τ₀⁻¹ c`). Hence for the frequency eigenvalue `λ(τ) = τ Λ(τ)` of Theorem 2.2.13,
`λ'(τ₀) = τ₀⁻¹ λ(τ₀) + (∫∫ c φ ψ − ∫∫ ∇φ · ∇ψ) / (τ₀ ∫∫ φ ψ)` (`exists_hasDerivAt_lam_freq`).

Route as in `DerivD`: the duality identity with two potentials (`dual_identity_pot`) gives the
exact difference quotient
`(Λ(τ) − Λ(τ₀)) / (τ − τ₀) = (∫∫ U τ Δψ + ∫∫ U τ c ψ) / (τ τ₀ ∫∫ U τ ψ)` for the branch `U τ` of
`exists_eigen_branch_fun_freq`, and the uniform convergence `U τ → φ₁` passes to the limit.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.dual_identity_pot`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.hasDerivAt_Lam_adj`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_hasDerivAt_lam_freq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **The duality identity with two potentials.** If `u_t − d₁ Δu − c₁ u = λ₁ u` and
`−v_t − d₂ Δv − c₂ v = λ₂ v` a.e. on `Ω × (0, 1)`, then
`(λ₁ − λ₂) ∫∫ u v = (d₂ − d₁) ∫∫ v Δu + ∫∫ (c₂ − c₁) u v`. -/
theorem dual_identity_pot {Ω : Set E} {O : Opens (E × ℝ)} (hΩ : IsSmoothConnectedDomain Ω)
    {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ} {uxx vxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut vt : E × ℝ → ℝ} (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1)) {d₁ d₂ l₁ l₂ : ℝ}
    (hueq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d₁ * uxx i i X - c₁ X * u X = l₁ * u X)
    (hveq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -vt X - ∑ i, d₂ * vxx i i X - c₂ X * v X = l₂ * v X) :
    (l₁ - l₂) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X * v X =
      (d₂ - d₁) * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * ∑ i, uxx i i X) +
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c₂ X - c₁ X) * (u X * v X) := by
  have hT := hu.integral_time_pair hv
  have hL := hu.integral_mul_lap_symm hΩ hv
  have I1 := hu.integrableOn_mul_lap hv.cont
  have I2 := hv.integrableOn_mul_lap hu.cont
  have I3 : IntegrableOn (fun X => u X * v X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hu.cont.mul hv.cont)
  have I4 : IntegrableOn (fun X => (c₂ X - c₁ X) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd ((hc₂.sub hc₁).mul (hu.cont.mul hv.cont))
  have hae : (fun X => v X * ut X + u X * vt X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)]
      fun X => ((d₁ * (v X * ∑ i, uxx i i X) - d₂ * (u X * ∑ i, vxx i i X)) +
        (l₁ - l₂) * (u X * v X)) - (c₂ X - c₁ X) * (u X * v X) := by
    filter_upwards [hueq, hveq] with X h1 h2
    rw [← Finset.mul_sum] at h1 h2
    linear_combination v X * h1 - u X * h2
  have J1 : IntegrableOn (fun X => d₁ * (v X * ∑ i, uxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I1.const_mul d₁
  have J2 : IntegrableOn (fun X => d₂ * (u X * ∑ i, vxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I2.const_mul d₂
  have J12 : IntegrableOn (fun X => d₁ * (v X * ∑ i, uxx i i X) - d₂ * (u X * ∑ i, vxx i i X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := J1.sub J2
  have J3 : IntegrableOn (fun X => (l₁ - l₂) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I3.const_mul _
  have J123 : IntegrableOn (fun X => (d₁ * (v X * ∑ i, uxx i i X) -
      d₂ * (u X * ∑ i, vxx i i X)) + (l₁ - l₂) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    J12.add J3
  rw [integral_congr_ae hae, integral_sub J123 I4, integral_add J12 J3, integral_sub J1 J2,
    integral_const_mul, integral_const_mul, integral_const_mul, ← hL] at hT
  linarith

/-- **The derivative formula in the frequency** (period-`1` form `Λ(τ)`): for `φ > 0` a
principal eigenfunction and `ψ > 0` an adjoint eigenfunction at `τ₀` (diffusion `τ₀⁻¹`,
potential `τ₀⁻¹ c`, both with `PerData`),
`Λ'(τ₀) = (∫∫ φ c ψ − ∫∫ ∇φ · ∇ψ) / (τ₀² ∫∫ φ ψ)`. -/
theorem hasDerivAt_Lam_adj (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {Lam : ℝ → ℝ}
    (hLam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Lam τ))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) {φ : E × ℝ → ℝ}
    (hφs : IsPeriodicParabolicStrongSolution Ω 1 (fun _ => τ₀⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 (fun X => τ₀⁻¹ * c X) (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun X => Lam τ₀ * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) {Dφ : E × ℝ → E →L[ℝ] ℝ}
    {φxx : Fin N → Fin N → E × ℝ → ℝ} {φt : E × ℝ → ℝ}
    (hφD : PerData Ω (cyl Ω hΩ.isOpen) φ Dφ φxx φt) {ψ : E × ℝ → ℝ}
    {Dψ : E × ℝ → E →L[ℝ] ℝ} {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}
    (hψD : PerData Ω (cyl Ω hΩ.isOpen) ψ Dψ ψxx ψt)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, τ₀⁻¹ * ψxx i i X - τ₀⁻¹ * c X * ψ X = Lam τ₀ * ψ X) :
    HasDerivAt Lam (((∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * (c X * ψ X)) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) /
      (τ₀ ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X)) τ₀ := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hQm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hQK : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  obtain ⟨φ1, hφ1s, hφ1pos, U, hUev, hUconv⟩ := exists_eigen_branch_fun_freq hN hΩ hc hLam hτ₀
  have hφ1c : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1) := hφ1s.2.1.1
  have hcψ : ContinuousOn (fun X => c X * ψ X) (closure Ω ×ˢ Icc 0 1) := hc.mul hψD.cont
  set I : ℝ → ℝ := fun s => ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, U s X * ψ X with hI
  set J : ℝ → ℝ := fun s => ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, U s X * ∑ i, ψxx i i X with hJ
  set K : ℝ → ℝ := fun s => ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, U s X * (c X * ψ X) with hK
  set I0 := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ1 X * ψ X with hI0def
  set J0 := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ1 X * ∑ i, ψxx i i X with hJ0
  set K0 := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ1 X * (c X * ψ X) with hK0
  -- the exact difference quotient
  have hident : ∀ᶠ s in 𝓝 τ₀, 0 < s ∧ 0 < I s ∧
      (Lam s - Lam τ₀) * I s = (τ₀⁻¹ - s⁻¹) * (J s + K s) := by
    filter_upwards [hUev, Ioi_mem_nhds hτ₀] with s hs hs'
    obtain ⟨hUs, hUpos⟩ := hs
    obtain ⟨DU, Uxx, Ut, hUD, hUeq⟩ := perData_of_strong hΩo hΩb hUs
    have hψeq' : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, τ₀⁻¹ * ψxx i i X - (fun X => τ₀⁻¹ * c X) X * ψ X = Lam τ₀ * ψ X := hψeq
    have h1 := dual_identity_pot hΩ hUD hψD (c₁ := fun X => s⁻¹ * c X)
      (c₂ := fun X => τ₀⁻¹ * c X) (continuousOn_const.mul hc) (continuousOn_const.mul hc)
      hUeq hψeq'
    rw [hUD.integral_mul_lap_symm hΩ hψD] at h1
    have h2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (τ₀⁻¹ * c X - s⁻¹ * c X) * (U s X * ψ X) =
        (τ₀⁻¹ - s⁻¹) * K s := by
      rw [hK, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun X => ?_)
      simp only
      ring
    beta_reduce at h1
    rw [h2] at h1
    refine ⟨hs', integral_pos_of_pos hΩ (hUD.cont.mul hψD.cont) fun X hX =>
      mul_pos (hUpos X hX) (hψpos X hX), ?_⟩
    rw [h1]
    ring
  have hconv : ∀ ε > 0, ∀ᶠ s in 𝓝 τ₀, ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, |U s X - φ1 X| ≤ ε :=
    fun ε hε => (hUconv ε hε).mono fun s hs X hX => hs X (hQK hX)
  have hIlim : Tendsto I (𝓝 τ₀) (𝓝 I0) :=
    tendsto_setIntegral_mul (integrableOn_cyl_of_continuousOn hΩb hψD.cont)
      (hUev.mono fun s hs => integrableOn_cyl_of_continuousOn hΩb (hs.1.2.1.1.mul hψD.cont))
      (integrableOn_cyl_of_continuousOn hΩb (hφ1c.mul hψD.cont)) hQm hconv
  have hJlim : Tendsto J (𝓝 τ₀) (𝓝 J0) :=
    tendsto_setIntegral_mul hψD.integrableOn_lap
      (hUev.mono fun s hs => hψD.integrableOn_mul_lap hs.1.2.1.1)
      (hψD.integrableOn_mul_lap hφ1c) hQm hconv
  have hKlim : Tendsto K (𝓝 τ₀) (𝓝 K0) :=
    tendsto_setIntegral_mul (integrableOn_cyl_of_continuousOn hΩb hcψ)
      (hUev.mono fun s hs => integrableOn_cyl_of_continuousOn hΩb (hs.1.2.1.1.mul hcψ))
      (integrableOn_cyl_of_continuousOn hΩb (hφ1c.mul hcψ)) hQm hconv
  have hI0 : 0 < I0 := integral_pos_of_pos hΩ (hφ1c.mul hψD.cont) fun X hX =>
    mul_pos (hφ1pos X hX) (hψpos X hX)
  have hden : Tendsto (fun s => s * τ₀ * I s) (𝓝 τ₀) (𝓝 (τ₀ * τ₀ * I0)) :=
    ((tendsto_id.mul tendsto_const_nhds).mul hIlim)
  have hlim : Tendsto (fun s => (J s + K s) / (s * τ₀ * I s)) (𝓝 τ₀)
      (𝓝 ((J0 + K0) / (τ₀ * τ₀ * I0))) :=
    (hJlim.add hKlim).div hden (by positivity)
  have hder : HasDerivAt Lam ((J0 + K0) / (τ₀ * τ₀ * I0)) τ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hident, self_mem_nhdsWithin] with s hss hne
    obtain ⟨hs0, hIs, hs⟩ := hss
    have hne' : s - τ₀ ≠ 0 := sub_ne_zero.2 hne
    have hden0 : s * τ₀ * I s ≠ 0 := by positivity
    have e : (τ₀⁻¹ - s⁻¹) * s * τ₀ = s - τ₀ := by field_simp
    rw [slope_def_field, div_eq_div_iff hden0 hne']
    linear_combination -(s * τ₀ * hs + (J s + K s) * e)
  -- identify the limit with the formula for `φ`
  obtain ⟨φ2, -, -, hsimp, -⟩ := hLam τ₀ hτ₀
  obtain ⟨k, hk⟩ := hsimp φ hφs
  obtain ⟨k1, hk1⟩ := hsimp φ1 hφ1s
  have hX₁ : ∃ X, X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := by
    have h := hΩ
    rw [isSmoothConnectedDomain_def] at h
    obtain ⟨x₁, hx₁⟩ := h.2.nonempty
    exact ⟨(x₁, 0), subset_closure hx₁, le_rfl, zero_le_one⟩
  obtain ⟨X₁, hX₁⟩ := hX₁
  have hk1ne : k1 ≠ 0 := by
    intro h0
    have := hk1 X₁ hX₁
    rw [h0, zero_mul] at this
    exact (hφ1pos X₁ hX₁).ne' this
  have hφa : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, φ X = (k / k1) * φ1 X := fun X hX => by
    rw [hk X hX, hk1 X hX]
    field_simp
  have hkne : k / k1 ≠ 0 := by
    intro h0
    have := hφa X₁ hX₁
    rw [h0, zero_mul] at this
    exact (hφpos X₁ hX₁).ne' this
  have hscale : ∀ g : E × ℝ → ℝ, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * g X =
      (k / k1) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ1 X * g X := fun g => by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hQm fun X hX => ?_
    simp only [hφa X (hQK hX)]
    ring
  have hgreen := hψD.integral_mul_lap_eq hΩ hφD.cont hφD.contD hφD.hasFDeriv
  rw [hscale] at hgreen
  have hform : ((∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * (c X * ψ X)) -
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) /
      (τ₀ ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X) = (J0 + K0) / (τ₀ * τ₀ * I0) := by
    rw [hscale ψ, hscale (fun X => c X * ψ X), ← hI0def, ← hK0]
    have e : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) =
        -((k / k1) * J0) := by rw [hJ0]; linarith
    rw [e]
    have hk0 : k ≠ 0 := (div_ne_zero_iff.1 hkne).1
    field_simp
    ring
  rw [hform]
  exact hder

/-- **The derivative of the frequency eigenvalue** `λ(τ)` of Theorem 2.2.13 (period `1/τ`,
potential `c(x, τ t)`), existence form: for `c` continuous on `Ω̄ × ℝ`, `1`-periodic, and
`τ₀ > 0`, there are positive `φ`, `ψ` (principal and adjoint eigenfunctions of the period-`1`
problem with diffusion `τ₀⁻¹` and potential `τ₀⁻¹ c`, eigenvalue `τ₀⁻¹ λ(τ₀)`) with
`λ'(τ₀) = τ₀⁻¹ λ(τ₀) + τ₀ (∫∫ φ c ψ − ∫∫ ∇φ · ∇ψ) / (τ₀² ∫∫ φ ψ)`. -/
theorem exists_hasDerivAt_lam_freq (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ (φ ψ : E × ℝ → ℝ) (Dφ Dψ : E × ℝ → E →L[ℝ] ℝ) (φxx ψxx : Fin N → Fin N → E × ℝ → ℝ)
      (φt ψt : E × ℝ → ℝ), PerData Ω (cyl Ω hΩ.isOpen) φ Dφ φxx φt ∧
      PerData Ω (cyl Ω hΩ.isOpen) ψ Dψ ψxx ψt ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        φt X - ∑ i, τ₀⁻¹ * φxx i i X - τ₀⁻¹ * c X * φ X = τ₀⁻¹ * lam τ₀ * φ X) ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, τ₀⁻¹ * ψxx i i X - τ₀⁻¹ * c X * ψ X = τ₀⁻¹ * lam τ₀ * ψ X) ∧
      HasDerivAt lam (τ₀⁻¹ * lam τ₀ + τ₀ * (((∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * (c X * ψ X)) -
          ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
            ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) /
          (τ₀ ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X))) τ₀ := by
  have hLam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
      (fun X => -inwardUnitNormal Ω X.1) 0 ((fun τ => τ⁻¹ * lam τ) τ) :=
    fun τ hτ => Ch02Freq.principal_freq_rescale hΩ.isOpen hτ (hlam τ hτ)
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  have hc₀ : ContinuousOn (fun X => τ₀⁻¹ * c X) (closure Ω ×ˢ univ) := continuousOn_const.mul hc
  have hc₀per : ∀ x ∈ closure Ω, ∀ t : ℝ, τ₀⁻¹ * c (x, t + 1) = τ₀⁻¹ * c (x, t) :=
    fun x hx t => by rw [hcper x hx t]
  obtain ⟨φ, hφs, hφpos, -⟩ := hLam τ₀ hτ₀
  obtain ⟨Dφ, φxx, φt, hφD, hφeq⟩ := perData_of_strong hΩ.isOpen hΩ.isBounded hφs
  obtain ⟨-, ψ, Dψ, ψxx, ψt, hψD, hψpos, hψeq⟩ :=
    exists_adjoint hΩ hc₀ hc₀per (inv_pos.2 hτ₀) (hLam τ₀ hτ₀)
  have hD := hasDerivAt_Lam_adj hN hΩ hcc hLam hτ₀ hφs hφpos hφD hψD hψpos hψeq
  have h2 := (hasDerivAt_id τ₀).mul hD
  refine ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, hφD, hψD, hφpos, hψpos, hφeq, hψeq, ?_⟩
  have e : (fun τ : ℝ => id τ * (τ⁻¹ * lam τ)) =ᶠ[𝓝 τ₀] lam := by
    filter_upwards [eventually_ne_nhds hτ₀.ne'] with τ hτ
    simp only [id]
    rw [mul_inv_cancel_left₀ hτ]
  have h3 := h2.congr_of_eventuallyEq e.symm
  simp only [id, one_mul] at h3
  exact h3

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
