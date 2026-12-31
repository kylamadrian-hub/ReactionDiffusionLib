/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.BranchFun
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# A uniformly convergent branch of eigenfunctions for the frequency family (internal)

Lam–Lou, §2.2.4 (Theorem 2.2.13). After the time dilation of
`Ch02Freq`, the frequency problem with period `1/τ` becomes the period-`1` problem with diffusion
`τ⁻¹` and potential `τ⁻¹ c`, principal eigenvalue `Λ(τ) = τ⁻¹ λ(τ)`. As in `BranchFun` (where the
diffusion rate is the parameter), the branch of `Ch02Param.exists_branch_pertRes` with
`σ(τ) = τ⁻¹`, `A(τ) = (τ₀ τ⁻¹) M_{τ₀⁻¹ c}` gives positive strong principal eigenfunctions `U τ` at
`τ` converging uniformly on `Ω̄ × [0, 1]` to a principal eigenfunction at `τ₀`
(`exists_eigen_branch_fun_freq`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.strong_of_branch_eq_freq`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_branch_data_freq`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_eigen_branch_fun_freq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.LamLou.Internal.Ch02Param
open scoped ENNReal NNReal BoundedContinuousFunction ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] {R0 B : Lp ℝ (ENNReal.ofReal q) (volume.restrict
    (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ] Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
  {RY : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) →L[ℝ]
    (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)}

/-- **The frequency branch equation gives a strong eigenfunction at `s`** (diffusion `s⁻¹`,
potential `s⁻¹ c`). -/
theorem strong_of_branch_eq_freq (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {τ₀ : ℝ}
    (hτ₀ : 0 < τ₀) (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω τ₀⁻¹ 1 q R0 B RY)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcm : MemLp (fun X => τ₀⁻¹ * c X) ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) {s μ : ℝ}
    (hs : 0 < s) {g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
    (hg : g - (s⁻¹ - τ₀⁻¹) • B g = (μ + 1) • R0 g + ((τ₀ * s⁻¹) • mulOp _ _ hcm) (R0 g)) :
    ∃ u : E × ℝ → ℝ, LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => s⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => s⁻¹ * c X)
      (fun X => -inwardUnitNormal Ω X.1) 0 u (fun X => μ * u X) ∧
      ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g X = u X := by
  have hsi : 0 < s⁻¹ := inv_pos.2 hs
  obtain ⟨u, ut, ux, uxx, hus, hW, hequ, hR0, hRY, hB⟩ := hspec g
  have hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      g X - (s⁻¹ - τ₀⁻¹) * ∑ i, uxx i i X = μ * u X + (s⁻¹ * c X - -1) * u X := by
    filter_upwards [Lp.coeFn_sub g ((s⁻¹ - τ₀⁻¹) • B g), Lp.coeFn_smul (s⁻¹ - τ₀⁻¹) (B g), hB,
      Lp.coeFn_add ((μ + 1) • R0 g) (((τ₀ * s⁻¹) • mulOp _ _ hcm) (R0 g)),
      Lp.coeFn_smul (μ + 1) (R0 g), Lp.coeFn_smul (τ₀ * s⁻¹) (mulOp _ _ hcm (R0 g)),
      coeFn_mulOp hcm (R0 g), hR0] with X e1 e2 e3 e4 e5 e6 e7 e8
    have h := congrFun (congrArg (fun f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1)) => (f : E × ℝ → ℝ)) hg) X
    simp only [smul_apply] at h e4
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e4 e5 e6
    have hτs : τ₀ * s⁻¹ * (τ₀⁻¹ * c X) = s⁻¹ * c X := by
      field_simp
    linear_combination -e1 + e2 + (s⁻¹ - τ₀⁻¹) * e3 + h + e4 + e5 + e6 + τ₀ * s⁻¹ * e7 +
      (μ + 1 + τ₀ * s⁻¹ * (τ₀⁻¹ * c X)) * e8 + u X * hτs
  have hcls : IsPerNeumannSol Ω s⁻¹ 1 q (fun X => μ * u X + (s⁻¹ * c X - -1) * u X) u :=
    isPerNeumannSol_diffusion hus hW hequ hF
  have hcs : ContinuousOn (fun X => s⁻¹ * c X) (closure Ω ×ˢ Icc 0 1) :=
    continuousOn_const.mul hc
  exact ⟨u, periodic_of_continuous hN hΩ hcs hq1 hsi (f := fun X => μ * u X)
    (continuousOn_const.mul hus.1) hcls, hRY⟩

/-- **Branch data for the frequency family** (resolvent form). -/
theorem exists_branch_data_freq (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {Lam : ℝ → ℝ}
    (hLam : ∀ τ : ℝ, 0 < τ → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Lam τ))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ φ1 : E × ℝ → ℝ, LamLou.IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => τ₀⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ₀⁻¹ * c X)
        (fun X => -inwardUnitNormal Ω X.1) 0 φ1 (fun X => Lam τ₀ * φ1 X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ1 X) ∧
      ∃ (F : ℝ → (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)) (f0 : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ),
        Tendsto F (𝓝 τ₀) (𝓝 f0) ∧ (∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), f0 X = φ1 X) ∧
        ∀ᶠ τ in 𝓝 τ₀, ∃ (μ : ℝ) (u : E × ℝ → ℝ), LamLou.IsPeriodicParabolicStrongSolution Ω 1
          (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
          (fun X => -inwardUnitNormal Ω X.1) 0 u (fun X => μ * u X) ∧
          ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), F τ X = u X := by
  have hq : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  have : Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3)) :=
    ⟨ENNReal.one_le_ofReal.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])⟩
  have hd₀ : 0 < τ₀⁻¹ := inv_pos.2 hτ₀
  obtain ⟨hΩo, hΩb, -⟩ := smoothConnected_facts hN hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, D, -, -, R0, B, RY, hR0c, hsp⟩ := exists_resolvent_ops_compact hN hΩ hd₀ one_pos hq
  have hspec : ResSpec Ω τ₀⁻¹ 1 ((N : ℝ) + 3) R0 B RY := fun g => by
    obtain ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6, -⟩ := hsp g
    exact ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6⟩
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  have hc₀ : ContinuousOn (fun X => τ₀⁻¹ * c X) (closure Ω ×ˢ Icc 0 1) :=
    continuousOn_const.mul hc
  have hcm : MemLp (fun X => τ₀⁻¹ * c X) ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    memLp_top_of_continuousOn hKc hc₀ hQm hQK
  obtain ⟨φ1, hφs, hφpos, hsimp, halg, -, -⟩ := hLam τ₀ hτ₀
  have hφc : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1) := hφs.2.1.1
  have hφL := (memLp_of_continuousOn_K hΩo hΩb hφc).2 (ENNReal.ofReal ((N : ℝ) + 3))
  obtain ⟨heq, hRY0⟩ := hspec.eigen_eq hN hΩ hd₀ hq1 hcm hφL hφs
  have hne := toLp_ne_zero_of_pos hN hΩ hφL hφpos
  obtain ⟨g₁, -, hg₁⟩ := exists_dual_vector ℝ (hφL.toLp φ1) (norm_ne_zero_iff.2 hne)
  have hnorm : (‖hφL.toLp φ1‖⁻¹ • g₁) (hφL.toLp φ1) = 1 := by
    rw [smul_apply, hg₁, smul_eq_mul, RCLike.ofReal_real_eq_id, id,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  have hσ : ContDiffAt ℝ 1 (fun τ : ℝ => τ⁻¹) τ₀ := contDiffAt_inv ℝ hτ₀.ne'
  have hA : ContDiffAt ℝ 1 (fun τ : ℝ => (τ₀ * τ⁻¹) •
      mulOp (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) (ENNReal.ofReal ((N : ℝ) + 3)) hcm) τ₀ :=
    (contDiffAt_const.mul hσ).smul contDiffAt_const
  have hA0 : (τ₀ * τ₀⁻¹) • mulOp (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))
      (ENNReal.ofReal ((N : ℝ) + 3)) hcm = mulOp _ _ hcm := by
    rw [mul_inv_cancel₀ hτ₀.ne', one_smul]
  obtain ⟨Ψ, -, -, hbr, hlim⟩ := exists_branch_pertRes (B := B) hR0c RY
    (σ := fun τ : ℝ => τ⁻¹) (A := fun τ : ℝ => (τ₀ * τ⁻¹) •
      mulOp (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) (ENNReal.ofReal ((N : ℝ) + 3)) hcm)
    (s0 := τ₀) (d0 := τ₀⁻¹) rfl (n := 1) one_ne_zero hσ hA (lam0 := Lam τ₀) (k := 1)
    (φ0 := hφL.toLp φ1) (by simp only [hA0]; exact heq) hnorm
    (by simp only [hA0]; exact hspec.ker hN hΩ hd₀ hq1 hc₀ hcm hφL hsimp)
    (by simp only [hA0]; exact hspec.range hN hΩ hd₀ hq1 hc₀ hcm hφc hφL halg)
  refine ⟨φ1, hφs, hφpos, _, _, hlim, fun X => by simp only [hA0]; exact hRY0 X, ?_⟩
  filter_upwards [hbr, Ioi_mem_nhds hτ₀] with s hb hs'
  obtain ⟨hsB, hφ, -⟩ := hb
  obtain ⟨g, hg0, hgY, hgf⟩ := pertRes_spec₂ (R0 := R0) (RY := RY) hsB
    (((Ψ s).1 + 1) • (Ψ s).2 + ((τ₀ * s⁻¹) • mulOp _ _ hcm) (Ψ s).2)
  have hg : g - (s⁻¹ - τ₀⁻¹) • B g =
      ((Ψ s).1 + 1) • R0 g + ((τ₀ * s⁻¹) • mulOp _ _ hcm) (R0 g) := by
    rw [hgf, ← hφ.trans hg0]
  obtain ⟨u, hper, hRY⟩ := strong_of_branch_eq_freq hN hΩ hτ₀ hq1 hspec hc hcm hs' hg
  exact ⟨(Ψ s).1, u, hper, fun X => by rw [hgY, hRY X]⟩

/-- **Uniformly convergent branch for the frequency family.** -/
theorem exists_eigen_branch_fun_freq (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {Lam : ℝ → ℝ}
    (hLam : ∀ τ : ℝ, 0 < τ → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Lam τ))
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) :
    ∃ φ1 : E × ℝ → ℝ, LamLou.IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => τ₀⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ₀⁻¹ * c X)
        (fun X => -inwardUnitNormal Ω X.1) 0 φ1 (fun X => Lam τ₀ * φ1 X) ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ1 X) ∧
      ∃ U : ℝ → E × ℝ → ℝ,
        (∀ᶠ τ in 𝓝 τ₀, LamLou.IsPeriodicParabolicStrongSolution Ω 1
          (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => τ⁻¹ * c X)
          (fun X => -inwardUnitNormal Ω X.1) 0 (U τ) (fun X => Lam τ * U τ X) ∧
          ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < U τ X) ∧
        ∀ ε > 0, ∀ᶠ τ in 𝓝 τ₀, ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |U τ X - φ1 X| ≤ ε := by
  obtain ⟨-, hΩb, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  obtain ⟨φ1, hφs, hφpos, F, f0, hlim, hf0, hev⟩ := exists_branch_data_freq hN hΩ hc hLam hτ₀
  refine ⟨φ1, hφs, hφpos, eigen_branch_of_data (hΩb.isCompact_closure.prod isCompact_Icc)
    ⟨(x₁, 1), subset_closure hx₁, zero_le_one, le_rfl⟩ hφs.2.1.1 hφpos hlim hf0 hev ?_⟩
  filter_upwards [Ioi_mem_nhds hτ₀] with s hs μ u hu hpos
  exact item4_pos hN hΩ (hLam s hs) μ u hu hpos

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
