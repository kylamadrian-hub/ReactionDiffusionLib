/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Adjoint
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.BranchFun

/-!
# The derivative of the principal eigenvalue in the diffusion rate (internal)

Lam–Lou, §2.2 (used for Theorem 2.2.13 and Remark 2.2.12). For continuous periodic `c`, the
principal eigenvalue `λ₁(d)` of `φ_t − d Δφ − c φ = λ φ` (Neumann, periodic) satisfies
`λ₁'(d₀) = ∫∫ ∇φ · ∇ψ / ∫∫ φ ψ` (`hasDerivAt_lam_adj`), where `φ > 0` is a principal
eigenfunction at `d₀` and `ψ > 0` solves the adjoint problem `−ψ_t − d₀ Δψ − c ψ = λ₁(d₀) ψ`
(`exists_adjoint`); integrals over `Ω × (0, 1)`.

Route (no abstract derivative of the branch is used): for the positive eigenfunctions `U d` at
`d` near `d₀` of `exists_eigen_branch_fun` (uniformly convergent to `φ₁`), the duality identity
gives the exact difference quotient
`(λ₁(d) − λ₁(d₀)) / (d − d₀) = −∫∫ U d Δψ / ∫∫ U d ψ`, and the right side converges by the uniform
convergence (`Δψ ∈ L¹`). Finally `φ = a φ₁` (simplicity) and `∫∫ φ Δψ = −∫∫ ∇φ · ∇ψ`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.tendsto_setIntegral_mul`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.hasDerivAt_lam_adj`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_hasDerivAt_lam`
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

/-- **Integrals against a fixed `L¹` function converge under uniform convergence.** -/
theorem tendsto_setIntegral_mul {α : Type*} [MeasurableSpace α] {μ : Measure α} {Q : Set α}
    {l : Filter ℝ} {U : ℝ → α → ℝ} {φ h : α → ℝ} (hh : IntegrableOn h Q μ)
    (hUi : ∀ᶠ s in l, IntegrableOn (fun X => U s X * h X) Q μ)
    (hφi : IntegrableOn (fun X => φ X * h X) Q μ) (hQ : MeasurableSet Q)
    (hconv : ∀ ε > 0, ∀ᶠ s in l, ∀ X ∈ Q, |U s X - φ X| ≤ ε) :
    Tendsto (fun s => ∫ X in Q, U s X * h X ∂μ) l (𝓝 (∫ X in Q, φ X * h X ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C := ∫ X in Q, |h X| ∂μ
  have hC : 0 ≤ C := setIntegral_nonneg hQ fun X _ => abs_nonneg _
  have hε' : 0 < ε / (C + 1) := div_pos hε (by linarith)
  filter_upwards [hUi, hconv _ hε'] with s hs hcs
  rw [Real.dist_eq, ← integral_sub hs hφi, ← Real.norm_eq_abs]
  have hb : ‖∫ X in Q, (U s X * h X - φ X * h X) ∂μ‖ ≤ ∫ X in Q, ε / (C + 1) * |h X| ∂μ := by
    refine norm_integral_le_of_norm_le (hh.abs.const_mul _) ?_
    filter_upwards [ae_restrict_mem hQ] with X hX
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hcs X hX) (abs_nonneg _)
  rw [integral_const_mul] at hb
  refine lt_of_le_of_lt hb ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
  nlinarith

/-- **The derivative formula in `d`**: for `φ > 0` a principal eigenfunction at `d₀`
and `ψ > 0` an adjoint eigenfunction at `d₀` (both with `PerData`),
`λ₁'(d₀) = ∫∫ ∇φ · ∇ψ / ∫∫ φ ψ` over `Ω × (0, 1)`. -/
theorem hasDerivAt_lam_adj (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {d₀ : ℝ} (hd₀ : 0 < d₀) {φ : E × ℝ → ℝ}
    (hφs : IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 c (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun X => lam d₀ * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) {Dφ : E × ℝ → E →L[ℝ] ℝ}
    {φxx : Fin N → Fin N → E × ℝ → ℝ} {φt : E × ℝ → ℝ}
    (hφD : PerData Ω (cyl Ω hΩ.isOpen) φ Dφ φxx φt) {ψ : E × ℝ → ℝ}
    {Dψ : E × ℝ → E →L[ℝ] ℝ} {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}
    (hψD : PerData Ω (cyl Ω hΩ.isOpen) ψ Dψ ψxx ψt)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d₀ * ψxx i i X - c X * ψ X = lam d₀ * ψ X) :
    HasDerivAt lam ((∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) /
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X) d₀ := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hQm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hQK : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  obtain ⟨φ1, hφ1s, hφ1pos, U, hUev, hUconv⟩ := exists_eigen_branch_fun hN hΩ hc hlam hd₀
  have hφ1c : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1) := hφ1s.2.1.1
  set I : ℝ → ℝ := fun s => ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, U s X * ψ X with hI
  set J : ℝ → ℝ := fun s => ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, U s X * ∑ i, ψxx i i X with hJ
  set I0 := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ1 X * ψ X with hI0def
  set J0 := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ1 X * ∑ i, ψxx i i X with hJ0
  -- the exact difference quotient
  have hident : ∀ᶠ s in 𝓝 d₀, 0 < I s ∧ (lam s - lam d₀) * I s = (d₀ - s) * J s := by
    filter_upwards [hUev] with s hs
    obtain ⟨hUs, hUpos⟩ := hs
    obtain ⟨DU, Uxx, Ut, hUD, hUeq⟩ := perData_of_strong hΩo hΩb hUs
    have h1 := dual_identity hΩ hUD hψD hUeq hψeq
    rw [hUD.integral_mul_lap_symm hΩ hψD] at h1
    exact ⟨integral_pos_of_pos hΩ (hUD.cont.mul hψD.cont) fun X hX =>
      mul_pos (hUpos X hX) (hψpos X hX), h1⟩
  -- convergence of the two integrals
  have hconv : ∀ ε > 0, ∀ᶠ s in 𝓝 d₀, ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, |U s X - φ1 X| ≤ ε :=
    fun ε hε => (hUconv ε hε).mono fun s hs X hX => hs X (hQK hX)
  have hIlim : Tendsto I (𝓝 d₀) (𝓝 I0) :=
    tendsto_setIntegral_mul (integrableOn_cyl_of_continuousOn hΩb hψD.cont)
      (hUev.mono fun s hs => integrableOn_cyl_of_continuousOn hΩb (hs.1.2.1.1.mul hψD.cont))
      (integrableOn_cyl_of_continuousOn hΩb (hφ1c.mul hψD.cont)) hQm hconv
  have hJlim : Tendsto J (𝓝 d₀) (𝓝 J0) :=
    tendsto_setIntegral_mul hψD.integrableOn_lap
      (hUev.mono fun s hs => hψD.integrableOn_mul_lap hs.1.2.1.1)
      (hψD.integrableOn_mul_lap hφ1c) hQm hconv
  have hI0 : 0 < I0 := integral_pos_of_pos hΩ (hφ1c.mul hψD.cont) fun X hX =>
    mul_pos (hφ1pos X hX) (hψpos X hX)
  have hlim : Tendsto (fun s => -(J s / I s)) (𝓝 d₀) (𝓝 (-(J0 / I0))) :=
    (hJlim.div hIlim hI0.ne').neg
  have hder : HasDerivAt lam (-(J0 / I0)) d₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds hident, self_mem_nhdsWithin] with s hss hne
    obtain ⟨hIs, hs⟩ := hss
    have hne' : s - d₀ ≠ 0 := sub_ne_zero.2 hne
    rw [slope_def_field]
    field_simp
    linear_combination -hs
  -- identify the limit with the formula for `φ`
  obtain ⟨φ2, -, hφ2pos, hsimp, -⟩ := hlam d₀ hd₀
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
  have hden := hscale ψ
  have hform : (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) /
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X = -(J0 / I0) := by
    rw [hden]
    have e : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1) =
        -((k / k1) * J0) := by rw [hJ0]; linarith
    rw [e, ← hI0def]
    have hk0 : k ≠ 0 := (div_ne_zero_iff.1 hkne).1
    field_simp
  rw [hform]
  exact hder

/-- **The derivative formula, existence form**: for `c` continuous on `Ω̄ × ℝ` and `1`-periodic,
at every `d₀ > 0` there are a positive principal eigenfunction `φ` and a positive adjoint
eigenfunction `ψ` (with `PerData`) such that `λ₁'(d₀) = ∫∫ ∇φ · ∇ψ / ∫∫ φ ψ`. -/
theorem exists_hasDerivAt_lam (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ (φ ψ : E × ℝ → ℝ) (Dφ Dψ : E × ℝ → E →L[ℝ] ℝ) (φxx ψxx : Fin N → Fin N → E × ℝ → ℝ)
      (φt ψt : E × ℝ → ℝ), PerData Ω (cyl Ω hΩ.isOpen) φ Dφ φxx φt ∧
      PerData Ω (cyl Ω hΩ.isOpen) ψ Dψ ψxx ψt ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        φt X - ∑ i, d₀ * φxx i i X - c X * φ X = lam d₀ * φ X) ∧
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, d₀ * ψxx i i X - c X * ψ X = lam d₀ * ψ X) ∧
      HasDerivAt lam ((∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          ∑ i, Dφ X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)) /
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X) d₀ := by
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨φ, hφs, hφpos, -⟩ := hlam d₀ hd₀
  obtain ⟨Dφ, φxx, φt, hφD, hφeq⟩ := perData_of_strong hΩ.isOpen hΩ.isBounded hφs
  obtain ⟨-, ψ, Dψ, ψxx, ψt, hψD, hψpos, hψeq⟩ := exists_adjoint hΩ hc hcper hd₀ (hlam d₀ hd₀)
  exact ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, hφD, hψD, hφpos, hψpos, hφeq, hψeq,
    hasDerivAt_lam_adj hN hΩ hcc hlam hd₀ hφs hφpos hφD hψD hψpos hψeq⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
