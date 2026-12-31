/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueClassicalSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch04.IsC21UpToBoundary
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_15
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19
import ReactionDiffusionLib.LamLou.Ch05.Thm5_2_2_ii
import ReactionDiffusionLib.LamLou.Internal.Ch05Par.Thm522
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.Monotone

/-!
# Lam–Lou, Theorem 5.2.4 (internal proof in the form of the statement)

In the book, for (5.11) with a given nonconstant intrinsic growth rate `m`:
1. if `∫_Ω m dx ≥ 0`, (5.11) has a unique positive equilibrium `θ_d` for every `d > 0` [...];
2. if `max_Ω̄ m ≤ 0`, every nonnegative solution `u` satisfies `u(x, t) → 0` [...];
3. if `∫_Ω m dx < 0` and `max_Ω̄ m > 0`, there is a critical diffusion rate
`d̂ ∈ (0, ∞)` [...].

`lamlou_thm_5_2_4_internal` has the binders and the statement of
`ReactionDiffusionLib.LamLou.lamlou_thm_5_2_4` (not imported). Ingredients: the principal
eigenvalue `μ_1(d)` of (5.12) exists for every `d > 0` (Theorem 1.3.6, for the continuous
extension of `m` to `Ω̄`), it is smooth and nondecreasing in `d`, with `∂μ_1/∂d > 0` as `m` is
nonconstant (Proposition 1.3.15), and `−sup m ≤ μ_1(d) ≤ −⨍ m` with the limits `−sup m` at
`d → 0+` and `−⨍ m` at `d → ∞` (Proposition 1.3.19); then Theorem 5.2.2.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_thm_5_2_4_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The principal eigenvalue `μ_1(d)` of the Neumann problem (5.12) `−dΔφ = mφ + μφ` exists for
every `d > 0` (Theorem 1.3.6, applied to the continuous extension of `m` to `Ω̄`). -/
theorem exists_neumann_mu1 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {m : E → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) :
    ∃ μ1 : ℝ → ℝ, ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hex : ∀ d : ℝ, 0 < d → ∃ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0 μ := by
    intro d hd
    obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 (c := m') (p0 := 0) ⟨hΩ, continuousOn_const,
      continuousOn_const, hm'c, SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ,
      fun _ _ => le_rfl⟩ ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
    exact ⟨μ, DiffusionDependence.isObliquePrincipalEigenvalue_congr_c hΩo hm'm hμ⟩
  choose! μ1 hμ1 using hex
  exact ⟨μ1, hμ1⟩

/-- A function `α`-Hölder on a bounded smooth domain is bounded above there. -/
theorem bddAbove_image_of_holderOnWith {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0}
    (hα : 0 < α) {m : E → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) : BddAbove (m '' Ω) := by
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  have hcpt : IsCompact (closure Ω) := hΩ.isSmoothBoundedDomain.isBounded.isCompact_closure
  obtain ⟨B, hB⟩ := hcpt.bddAbove_image hm'c
  refine ⟨B, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [← hm'm hx]
  exact hB ⟨x, subset_closure hx, rfl⟩

/-- The average over a bounded smooth domain has the sign of the integral. -/
theorem setAverage_neg_of_integral_neg {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {m : E → ℝ} (h : (∫ x in Ω, m x) < 0) : ⨍ x in Ω, m x < 0 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have h0 : volume Ω ≠ 0 := (hΩo.measure_pos volume hne).ne'
  have htop : volume Ω ≠ ⊤ := hΩ.isSmoothBoundedDomain.isBounded.measure_lt_top.ne
  rw [setAverage_eq]
  exact smul_neg_of_pos_of_neg (inv_pos.2 (ENNReal.toReal_pos h0 htop)) h

/-- The average has the sign of the integral (nonnegative case). -/
theorem setAverage_nonneg_of_integral_nonneg {Ω : Set E} {m : E → ℝ}
    (h : 0 ≤ ∫ x in Ω, m x) : 0 ≤ ⨍ x in Ω, m x := by
  rw [setAverage_eq]
  exact smul_nonneg (inv_nonneg.2 ENNReal.toReal_nonneg) h

/-- **Lam–Lou, Theorem 5.2.4** (p. 103), in the form of the statement `lamlou_thm_5_2_4`. -/
theorem lamlou_thm_5_2_4_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω)
    (hm_nc : ∃ x ∈ Ω, ∃ y ∈ Ω, m x ≠ m y) :
    (0 ≤ ∫ x in Ω, m x → ∀ d : ℝ, 0 < d →
      ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
          Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x -
              s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x) ∧
        (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
            Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x
                - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ') →
          (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
        ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 <
            T →
              IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin
                  N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                  (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
              IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
          ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
          TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) ∧
    ((∀ x ∈ Ω, m x ≤ 0) → ∀ d : ℝ, 0 < d →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 < T
          →
            IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin N)
                ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin
                N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
            IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
            IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
        (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
        TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω) ∧
    ((∫ x in Ω, m x) < 0 → (∃ x ∈ Ω, 0 < m x) → ∃ dhat : ℝ, 0 < dhat ∧
      (∀ d : ℝ, 0 < d → d < dhat →
        ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 :
            Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x
                - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x) ∧
          (∀ θ' : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1
              : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s *
                  (m x - s)) θ' ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ') →
            (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ' x) → ∀ x ∈ closure Ω, θ' x = θ x) ∧
          ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0
              < T →
                IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                    (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
                IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                    (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
                IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                    -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
                IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                    -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
            ((∀ x ∈ closure Ω, 0 ≤ u (x, 0)) ∧ ∃ x ∈ Ω, u (x, 0) ≠ 0) →
            TendstoUniformlyOn (fun t x => u (x, t)) θ atTop Ω) ∧
      ∀ d : ℝ, dhat ≤ d →
        ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, (ContinuousOn u (closure Ω ×ˢ Ici 0) ∧ ∀ T : ℝ, 0 <
            T →
              IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N) (Fin
                  N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T) (fun _ => d • (1 : Matrix (Fin N)
                  (Fin N) ℝ)) 0 0 (fun X s _ => s * (m X.1 - s)) u ∧
              IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u ∧
              IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T) (fun X =>
                  -inwardUnitNormal Ω X.1) (fun _ => 0) (fun _ => 0) u) →
          (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) →
          TendstoUniformlyOn (fun t x => u (x, t)) (fun _ => 0) atTop Ω) := by
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨μ1, hμ1⟩ := exists_neumann_mu1 hΩ hα hm
  have hp0 : ContinuousOn (0 : E → ℝ) (closure Ω) ∧ ContDiffOn ℝ 1 (0 : E → ℝ) Ω ∧
      ∃ K : ℝ≥0, (∀ x ∈ Ω, ‖fderiv ℝ (0 : E → ℝ) x‖ ≤ K) ∧
        HolderOnWith K α (fderiv ℝ (0 : E → ℝ)) Ω :=
    ⟨continuousOn_const, contDiffOn_const, 0, fun x _ => by simp, fun x _ y _ => by simp⟩
  have h15 := lamlou_prop_1_3_15 hΩ hα hα1 hm (p0 := 0) (fun _ _ => le_rfl) hp0 hμ1
  have h19 := lamlou_prop_1_3_19 hΩ hα hα1 hm
  have hb19 : ∀ d : ℝ, 0 < d → -sSup (m '' Ω) ≤ μ1 d ∧ μ1 d ≤ -⨍ x in Ω, m x :=
    fun d hd => h19.1 d hd _ (hμ1 d hd)
  have hlim := h19.2.1 μ1 hμ1
  have hmono : MonotoneOn μ1 (Ioi 0) := h15.2.1
  have hcont : ContinuousOn μ1 (Ioi 0) := h15.1.continuousOn
  have hsm : StrictMonoOn μ1 (Ioi 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont fun d hd => ?_
    rw [interior_Ioi] at hd
    exact h15.2.2 (Or.inl hm_nc) d hd
  refine ⟨fun hint d hd => ?_, fun hm0 d hd => ?_, fun hint hpos => ?_⟩
  · -- part 1: `μ_1(d) < μ_1(d + 1) ≤ −⨍ m ≤ 0`
    have havg := setAverage_nonneg_of_integral_nonneg hint
    have hneg : μ1 d < 0 := by
      have h1 := hsm (show d ∈ Ioi (0 : ℝ) from hd) (show d + 1 ∈ Ioi (0 : ℝ) by
        simp only [mem_Ioi]; linarith) (by linarith)
      linarith [(hb19 (d + 1) (by linarith)).2]
    obtain ⟨θ, h1, h2, h3, -, h5⟩ := lamlou_thm_5_2_2_ii hΩ hα hα1 hm hd (hμ1 d hd) hneg
    exact ⟨θ, h1, h2, h3, h5⟩
  · -- part 2: `μ_1(d) ≥ −sup m ≥ 0`
    have hsup : sSup (m '' Ω) ≤ 0 :=
      csSup_le (hne.image m) (by rintro _ ⟨x, hx, rfl⟩; exact hm0 x hx)
    exact Ch05Par.lamlou_thm_5_2_2_i_internal hΩ hα hα1 hm hd (hμ1 d hd)
      (by linarith [(hb19 d hd).1])
  · -- part 3: `d̂ = sup {d > 0 : μ_1(d) < 0}`
    have hbdd := bddAbove_image_of_holderOnWith hΩ hα hm
    obtain ⟨x0, hx0, hmx0⟩ := hpos
    have hsup : 0 < sSup (m '' Ω) := lt_of_lt_of_le hmx0 (le_csSup hbdd ⟨x0, hx0, rfl⟩)
    have havg := setAverage_neg_of_integral_neg hΩ hint
    have h0 : ∀ᶠ d in 𝓝[>] 0, μ1 d < 0 := hlim.1.eventually (gt_mem_nhds (by linarith))
    have hinf : ∀ᶠ d in atTop, 0 < μ1 d := hlim.2.eventually (lt_mem_nhds (by linarith))
    set S : Set ℝ := {d : ℝ | 0 < d ∧ μ1 d < 0} with hS
    obtain ⟨d0, hd0⟩ : ∃ d0 : ℝ, 0 < d0 ∧ μ1 d0 < 0 :=
      ((h0.and self_mem_nhdsWithin).exists).imp fun d h => ⟨h.2, h.1⟩
    obtain ⟨D, hD⟩ := (hinf.and (eventually_gt_atTop 0)).exists
    have hSbdd : BddAbove S := by
      refine ⟨D, fun d hdS => ?_⟩
      by_contra h
      push Not at h
      have := hmono (show D ∈ Ioi (0 : ℝ) from hD.2) (show d ∈ Ioi (0 : ℝ) from hdS.1) h.le
      linarith [hdS.2, hD.1]
    have hSne : S.Nonempty := ⟨d0, hd0⟩
    have hdhat : 0 < sSup S := lt_of_lt_of_le hd0.1 (le_csSup hSbdd hd0)
    refine ⟨sSup S, hdhat, fun d hd hdlt => ?_, fun d hdge => ?_⟩
    · obtain ⟨d', hd'S, hdd'⟩ := exists_lt_of_lt_csSup hSne hdlt
      have hneg : μ1 d < 0 :=
        lt_of_le_of_lt (hmono (show d ∈ Ioi (0 : ℝ) from hd) (show d' ∈ Ioi (0 : ℝ) from hd'S.1)
          hdd'.le) hd'S.2
      obtain ⟨θ, h1, h2, h3, -, h5⟩ := lamlou_thm_5_2_2_ii hΩ hα hα1 hm hd (hμ1 d hd) hneg
      exact ⟨θ, h1, h2, h3, h5⟩
    · have hdpos : 0 < d := lt_of_lt_of_le hdhat hdge
      have hnn : 0 ≤ μ1 d := by
        by_contra hlt
        push Not at hlt
        have hev : ∀ᶠ e in 𝓝 d, μ1 e < 0 :=
          (hcont.continuousAt (Ioi_mem_nhds hdpos)).eventually (gt_mem_nhds hlt)
        obtain ⟨e, he, hde⟩ :=
          ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin :
            ∀ᶠ e in 𝓝[>] d, e ∈ Ioi d)).exists
        have hde' : d < e := hde
        have : e ≤ sSup S := le_csSup hSbdd ⟨lt_trans hdpos hde', he⟩
        linarith
      exact Ch05Par.lamlou_thm_5_2_2_i_internal hΩ hα hα1 hm hdpos (hμ1 d hdpos) hnn

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
