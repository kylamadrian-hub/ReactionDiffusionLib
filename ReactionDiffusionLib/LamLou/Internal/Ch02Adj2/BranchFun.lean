/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.EigenSmooth
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# A uniformly convergent branch of principal eigenfunctions in `d` (internal)

Lam–Lou, §2.2. For a continuous potential `c` and the principal eigenvalues
`λ₁(d)` of `φ_t − d Δφ − c φ = λ φ` (Neumann, periodic), the implicit-function branch of
`Ch02Param.exists_branch_pertRes` at `d₀` gives, for `d` near `d₀`, positive strong principal
eigenfunctions `U d` at `d` that converge to a principal eigenfunction `φ₁` at `d₀` uniformly on
`Ω̄ × [0, 1]` (`exists_eigen_branch_fun`). The functions are the continuous representatives
`R_Y g` of the branch, so the convergence is that of `R_Y(d) f(d)` in the sup norm.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_eigen_branch_fun`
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

/-- **The branch equation gives a strong eigenfunction at `s`**: if
`g − (s − d₀) B g = (μ + 1) R₀ g + M_c R₀ g`, the continuous representative `u = R_Y g` is a
periodic strong solution of `u_t − s Δu − c u = μ u`. -/
theorem strong_of_branch_eq (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω) {d₀ : ℝ}
    (hq1 : (N : ℝ) + 1 ≤ q) (hspec : ResSpec Ω d₀ 1 q R0 B RY) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))) {s μ : ℝ} (hs : 0 < s)
    {g : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1))}
    (hg : g - (s - d₀) • B g = (μ + 1) • R0 g + mulOp _ _ hcm (R0 g)) :
    ∃ u : E × ℝ → ℝ, LamLou.IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => s • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0 u
      (fun X => μ * u X) ∧ ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), RY g X = u X := by
  obtain ⟨u, ut, ux, uxx, hus, hW, hequ, hR0, hRY, hB⟩ := hspec g
  have hF : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)),
      g X - (s - d₀) * ∑ i, uxx i i X = μ * u X + (c X - -1) * u X := by
    filter_upwards [Lp.coeFn_sub g ((s - d₀) • B g), Lp.coeFn_smul (s - d₀) (B g), hB,
      Lp.coeFn_add ((μ + 1) • R0 g) (mulOp _ _ hcm (R0 g)), Lp.coeFn_smul (μ + 1) (R0 g),
      coeFn_mulOp hcm (R0 g), hR0] with X e1 e2 e3 e4 e5 e6 e7
    have h := congrFun (congrArg (fun f : Lp ℝ (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc (0 :
        ℝ) 1)) => (f : E × ℝ → ℝ)) hg) X
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 e4 e5
    linear_combination -e1 + e2 + (s - d₀) * e3 + h + e4 + e5 + e6 + (μ + 1 + c X) * e7
  have hcls : IsPerNeumannSol Ω s 1 q (fun X => μ * u X + (c X - -1) * u X) u :=
    isPerNeumannSol_diffusion hus hW hequ hF
  exact ⟨u, periodic_of_continuous hN hΩ hc hq1 hs (f := fun X => μ * u X)
    (continuousOn_const.mul hus.1) hcls, hRY⟩

/-- **Branch data** (resolvent form): a positive principal eigenfunction `φ₁` at `d₀`, functions
`F d` in `C(Ω̄ × [0, 1])` with `F d → φ₁` uniformly, and for `d` near `d₀` some `μ` with `F d` a
periodic strong solution of `u_t − d Δu − c u = μ u`. -/
theorem exists_branch_data (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ φ1 : E × ℝ → ℝ, LamLou.IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
        φ1 (fun X => lam d₀ * φ1 X) ∧ (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ1 X) ∧
      ∃ (F : ℝ → (↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ)) (f0 : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1) →ᵇ ℝ),
        Tendsto F (𝓝 d₀) (𝓝 f0) ∧ (∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), f0 X = φ1 X) ∧
        ∀ᶠ d in 𝓝 d₀, ∃ (μ : ℝ) (u : E × ℝ → ℝ), LamLou.IsPeriodicParabolicStrongSolution Ω 1
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
          u (fun X => μ * u X) ∧ ∀ X : ↥(closure Ω ×ˢ Icc (0 : ℝ) 1), F d X = u X := by
  have hq : (N : ℝ) + 2 < (N : ℝ) + 3 := by linarith
  have : Fact (1 ≤ ENNReal.ofReal ((N : ℝ) + 3)) :=
    ⟨ENNReal.one_le_ofReal.2 (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])⟩
  obtain ⟨hΩo, hΩb, -⟩ := smoothConnected_facts hN hΩ
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioc
  have hQK : Ω ×ˢ Ioc (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioc_subset_Icc_self
  have hKc : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, D, -, -, R0, B, RY, hR0c, hsp⟩ := exists_resolvent_ops_compact hN hΩ hd₀ one_pos hq
  have hspec : ResSpec Ω d₀ 1 ((N : ℝ) + 3) R0 B RY := fun g => by
    obtain ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6, -⟩ := hsp g
    exact ⟨u, ut, ux, uxx, a1, a2, a3, a4, a5, a6⟩
  have hq1 : (N : ℝ) + 1 ≤ (N : ℝ) + 3 := by linarith
  have hcm : MemLp c ⊤ (volume.restrict (Ω ×ˢ Ioc (0 : ℝ) 1)) :=
    memLp_top_of_continuousOn hKc hc hQm hQK
  obtain ⟨φ1, hφs, hφpos, hsimp, halg, -, -⟩ := hlam d₀ hd₀
  have hφc : ContinuousOn φ1 (closure Ω ×ˢ Icc 0 1) := hφs.2.1.1
  have hφL := (memLp_of_continuousOn_K hΩo hΩb hφc).2 (ENNReal.ofReal ((N : ℝ) + 3))
  obtain ⟨heq, hRY0⟩ := hspec.eigen_eq hN hΩ hd₀ hq1 hcm hφL hφs
  have hne := toLp_ne_zero_of_pos hN hΩ hφL hφpos
  obtain ⟨g₁, -, hg₁⟩ := exists_dual_vector ℝ (hφL.toLp φ1) (norm_ne_zero_iff.2 hne)
  have hnorm : (‖hφL.toLp φ1‖⁻¹ • g₁) (hφL.toLp φ1) = 1 := by
    rw [smul_apply, hg₁, smul_eq_mul, RCLike.ofReal_real_eq_id, id,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
  obtain ⟨Ψ, -, -, hbr, hlim⟩ := exists_branch_pertRes (B := B) hR0c RY (σ := id)
    (A := fun _ => mulOp _ _ hcm) (s0 := d₀) (d0 := d₀) rfl (n := 1) one_ne_zero contDiffAt_id
    contDiffAt_const heq hnorm (hspec.ker hN hΩ hd₀ hq1 hc hcm hφL hsimp)
    (hspec.range hN hΩ hd₀ hq1 hc hcm hφc hφL halg)
  refine ⟨φ1, hφs, hφpos, _, _, hlim, hRY0, ?_⟩
  filter_upwards [hbr, Ioi_mem_nhds hd₀] with s hb hs'
  obtain ⟨hsB, hφ, -⟩ := hb
  obtain ⟨g, hg0, hgY, hgf⟩ := pertRes_spec₂ (R0 := R0) (RY := RY) hsB
    (((Ψ s).1 + 1) • (Ψ s).2 + mulOp _ _ hcm (Ψ s).2)
  simp only [id] at hgf hφ hgY
  have hg : g - (s - d₀) • B g = ((Ψ s).1 + 1) • R0 g + mulOp _ _ hcm (R0 g) := by
    rw [hgf, ← hφ.trans hg0]
  obtain ⟨u, hper, hRY⟩ := strong_of_branch_eq hN hΩ hq1 hspec hc hcm hs' hg
  exact ⟨(Ψ s).1, u, hper, fun X => by simp only [id]; rw [hgY, hRY X]⟩

/-- **From branch data to a uniformly convergent branch of positive eigenfunctions** (abstract
form). `S d u μ`: `u` is an eigenfunction for `μ` of the problem at the parameter `d`; `h4`:
positive eigenfunctions belong to `lam d` (item 4 of the principal eigenvalue). -/
theorem eigen_branch_of_data {K : Set (E × ℝ)} (hKc : IsCompact K) (hKne : K.Nonempty)
    {φ1 : E × ℝ → ℝ} (hφc : ContinuousOn φ1 K) (hφpos : ∀ X ∈ K, 0 < φ1 X)
    {F : ℝ → (↥K →ᵇ ℝ)} {f0 : ↥K →ᵇ ℝ} {d₀ : ℝ} (hlim : Tendsto F (𝓝 d₀) (𝓝 f0))
    (hf0 : ∀ X : ↥K, f0 X = φ1 X) {S : ℝ → (E × ℝ → ℝ) → ℝ → Prop} {lam : ℝ → ℝ}
    (hev : ∀ᶠ d in 𝓝 d₀, ∃ (μ : ℝ) (u : E × ℝ → ℝ), S d u μ ∧ ∀ X : ↥K, F d X = u X)
    (h4 : ∀ᶠ d in 𝓝 d₀, ∀ (μ : ℝ) (u : E × ℝ → ℝ), S d u μ → (∀ X ∈ K, 0 < u X) → μ = lam d) :
    ∃ U : ℝ → E × ℝ → ℝ, (∀ᶠ d in 𝓝 d₀, S d (U d) (lam d) ∧ ∀ X ∈ K, 0 < U d X) ∧
      ∀ ε > 0, ∀ᶠ d in 𝓝 d₀, ∀ X ∈ K, |U d X - φ1 X| ≤ ε := by
  obtain ⟨X₀, hX₀, hmin⟩ := hKc.exists_isMinOn hKne hφc
  have hm0 : 0 < φ1 X₀ := hφpos X₀ hX₀
  have hclose : ∀ ε > 0, ∀ᶠ d in 𝓝 d₀, ∀ X : ↥K, |F d X - φ1 X| < ε := fun ε hε => by
    filter_upwards [hlim (Metric.ball_mem_nhds f0 hε)] with s hs X
    have h1 : dist (F s X) (f0 X) < ε := (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hs
    rwa [hf0 X, Real.dist_eq] at h1
  obtain ⟨P, hP⟩ : ∃ P : ℝ → (E × ℝ → ℝ) → Prop, P = fun s u => S s u (lam s) ∧
      (∀ X ∈ K, 0 < u X) ∧ ∀ X : ↥K, F s X = u X := ⟨_, rfl⟩
  have hex : ∀ᶠ s in 𝓝 d₀, ∃ u, P s u := by
    subst hP
    filter_upwards [hev, hclose _ hm0, h4] with s ⟨μ, u, hS, hFu⟩ hFs h4s
    have hpos : ∀ X ∈ K, 0 < u X := by
      intro X hX
      have h1 := hFs ⟨X, hX⟩
      rw [hFu ⟨X, hX⟩] at h1
      have h2 : φ1 X₀ ≤ φ1 X := hmin hX
      linarith [neg_abs_le (u X - φ1 X)]
    have hμ := h4s μ u hS hpos
    rw [hμ] at hS
    exact ⟨u, hS, hpos, hFu⟩
  have hall : ∀ s, ∃ u, (∃ u', P s u') → P s u := fun s => by
    by_cases h : ∃ u', P s u'
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose U hU using hall
  have hUP : ∀ᶠ s in 𝓝 d₀, P s (U s) := hex.mono fun s hs => hU s hs
  subst hP
  refine ⟨U, hUP.mono fun s hs => ⟨hs.1, hs.2.1⟩, fun ε hε => ?_⟩
  filter_upwards [hUP, hclose ε hε] with s hs hFs X hX
  have h1 := hFs ⟨X, hX⟩
  rw [hs.2.2 ⟨X, hX⟩] at h1
  exact h1.le

/-- Item 4 of the principal eigenvalue in the form used by `eigen_branch_of_data`. -/
theorem item4_pos (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {c : E × ℝ → ℝ} {l : ℝ}
    (hl : LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1 a 0 c
      (fun X => -inwardUnitNormal Ω X.1) 0 l) (μ : ℝ) (u : E × ℝ → ℝ)
    (hu : LamLou.IsPeriodicParabolicStrongSolution Ω 1 a 0 c
      (fun X => -inwardUnitNormal Ω X.1) 0 u (fun X => μ * u X))
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) : μ = l := by
  obtain ⟨-, -, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  obtain ⟨-, -, -, -, -, -, h4⟩ := hl
  exact h4 μ u hu (fun X hX => (hpos X hX).le) ⟨(x₁, 1), ⟨hx₁, zero_lt_one, le_rfl⟩,
    (hpos _ ⟨subset_closure hx₁, zero_le_one, le_rfl⟩).ne'⟩

/-- **Branch of principal eigenfunctions, uniform convergence.** For `d₀ > 0` there are a positive
principal eigenfunction `φ₁` at `d₀` and functions `U d`, for `d` near `d₀` positive strong
principal eigenfunctions at `d`, with `U d → φ₁` uniformly on `Ω̄ × [0, 1]` as `d → d₀`. -/
theorem exists_eigen_branch_fun (hN : 0 < N) (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {lam : ℝ → ℝ}
    (hlam : ∀ d : ℝ, 0 < d → LamLou.IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam d))
    {d₀ : ℝ} (hd₀ : 0 < d₀) :
    ∃ φ1 : E × ℝ → ℝ, LamLou.IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => d₀ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
        φ1 (fun X => lam d₀ * φ1 X) ∧ (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ1 X) ∧
      ∃ U : ℝ → E × ℝ → ℝ,
        (∀ᶠ d in 𝓝 d₀, LamLou.IsPeriodicParabolicStrongSolution Ω 1
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
          (U d) (fun X => lam d * U d X) ∧ ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < U d X) ∧
        ∀ ε > 0, ∀ᶠ d in 𝓝 d₀, ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |U d X - φ1 X| ≤ ε := by
  obtain ⟨-, hΩb, x₁, hx₁⟩ := smoothConnected_facts hN hΩ
  obtain ⟨φ1, hφs, hφpos, F, f0, hlim, hf0, hev⟩ := exists_branch_data hN hΩ hc hlam hd₀
  refine ⟨φ1, hφs, hφpos, eigen_branch_of_data (hΩb.isCompact_closure.prod isCompact_Icc)
    ⟨(x₁, 1), subset_closure hx₁, zero_le_one, le_rfl⟩ hφs.2.1.1 hφpos hlim hf0 hev ?_⟩
  filter_upwards [Ioi_mem_nhds hd₀] with s hs μ u hu hpos
  exact item4_pos hN hΩ (hlam s hs) μ u hu hpos

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
