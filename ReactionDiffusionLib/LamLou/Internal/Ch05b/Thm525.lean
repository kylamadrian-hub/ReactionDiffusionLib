/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05b.Thm524
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_19
import ReactionDiffusionLib.LamLou.Ch05.Thm5_2_2_ii
import ReactionDiffusionLib.LamLou.Internal.Ch05.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch05.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch05.Necessity
import ReactionDiffusionLib.LamLou.Internal.Ch05.Prop521
import ReactionDiffusionLib.LamLou.Internal.Ch05.Uniqueness
import ReactionDiffusionLib.LamLou.Internal.Comparison.Equality
import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Regularity
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.Limit

/-!
# Lam–Lou, Theorem 5.2.5, second part (large diffusion)

"2. If `∫_Ω m dx > 0`, then `θ_d` exists for all `d > 0` and `lim_{d→∞} θ_d = ⨍_Ω m dx`."

`lamlou_thm_5_2_5_part2_internal` is the second conjunct of the statement
`ReactionDiffusionLib.LamLou.lamlou_thm_5_2_5` (binders `hΩ hα hα1 hm`), uniform convergence on
`Ω`. Route (differs from the book): with `μ_1(d) < 0` the principal eigenvalue of (5.12) and
`φ_d > 0` its eigenfunction normalized by `sup_Ω φ_d = 1`, `s φ_d` with `s = −μ_1(d)` is a
classical subequilibrium and `(s/κ) φ_d` is a classical superequilibrium as soon as `φ_d ≥ κ`
in `Ω`; by the comparison principle for the logistic equation
(`Ch05.le_of_isClassicalSub_of_isClassicalSuper`), `−μ_1(d) φ_d ≤ θ_d ≤ (−μ_1(d)/κ) φ_d`. As
`d → ∞`, `μ_1(d) → −⨍ m` and `φ_d → 1` uniformly on `Ω̄` (Proposition 1.3.19).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05b.lamlou_thm_5_2_5_part2_internal`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05b

open Set Filter Topology MeasureTheory TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped NNReal Pointwise

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The average over a bounded smooth domain has the sign of the integral (positive case). -/
theorem setAverage_pos_of_integral_pos {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {m : E → ℝ} (h : 0 < ∫ x in Ω, m x) : 0 < ⨍ x in Ω, m x := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have h0 : volume Ω ≠ 0 := (hΩo.measure_pos volume hne).ne'
  have htop : volume Ω ≠ ⊤ := hΩ.isSmoothBoundedDomain.isBounded.measure_lt_top.ne
  rw [setAverage_eq]
  exact smul_pos (inv_pos.2 (ENNReal.toReal_pos h0 htop)) h

/-- **Eigenfunction bounds for the positive equilibrium.** If `μ < 0` is the principal
eigenvalue of (5.12) with eigenfunction `φ`, `φ > 0` on `Ω̄`, `κ ≤ φ ≤ 1` in `Ω` (`κ > 0`), then
every positive equilibrium `θ` satisfies `−μ φ ≤ θ ≤ (−μ/κ) φ` in `Ω`. -/
theorem eigen_bounds {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {m : E → ℝ} (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) {d : ℝ} (hd : 0 < d)
    {μ : ℝ} (hμ : μ < 0) {φ : E → ℝ}
    (hφ : IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m
      (fun x => -inwardUnitNormal Ω x) 0 φ (fun x => μ * φ x))
    (hφpos : ∀ x ∈ closure Ω, 0 < φ x) (hφ1 : ∀ x ∈ Ω, φ x ≤ 1) {κ : ℝ} (hκ : 0 < κ)
    (hφκ : ∀ x ∈ Ω, κ ≤ φ x) {θ : E → ℝ}
    (hθ : IsObliqueClassicalSubequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ ∧
      IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0
        (fun x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ)
    (hθpos : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ Ω, δ ≤ θ x) :
    ∀ x ∈ Ω, -μ * φ x ≤ θ x ∧ θ x ≤ (-μ / κ) * φ x := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨m', hm'c, hm'm⟩ := Ch05.exists_continuousOn_closure_eqOn_of_holderOnWith hα hm
  obtain ⟨K, hK⟩ := hm
  have hm'H : ∃ K : ℝ≥0, HolderOnWith K α m' Ω := ⟨K, Ch05.holderOnWith_congr hm'm hK⟩
  have hsetN := Ch05.isObliqueEllipticSetting_neumann hΩ hd hm'c
  have hφ' := SmallDiffusion.isObliqueStrongSolution_congr_c hΩo hm'm.symm hφ
  have hφ2 := InteriorRegularity.contDiffOn_of_isObliqueStrongSolution hsetN hα hα1
    (fun i j => ⟨0, Ch05.holderOnWith_const _ _⟩) ⟨0, Ch05.holderOnWith_const _ _⟩ hm'H μ φ hφ'
  -- the classical equilibrium `θ`
  have hθcl := Ch05.isObliqueClassicalSolution_congr_c
    (c' := fun x => m' x - (fun _ => (1 : ℝ)) x * θ x)
    (fun x hx => by simp only [hm'm hx, one_mul]) (Ch05.subSuper_iff_classical_one.mp hθ)
  obtain ⟨δ, hδ, hδθ⟩ := hθpos
  have hθc : ContinuousOn θ (closure Ω) := hθcl.2.1
  have hθpos' : ∀ x ∈ closure Ω, 0 < θ x := fun x hx =>
    lt_of_lt_of_le hδ (ContinuousWithinAt.closure_le hx continuousWithinAt_const
      ((hθc x hx).mono subset_closure) hδθ)
  -- `s φ` for `s > 0` solves `L(sφ) = μ (sφ)`
  have hcl : ∀ s : ℝ, IsObliqueClassicalSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 m' (fun x => -inwardUnitNormal Ω x) 0 μ (fun x => s * φ x) := fun s =>
    Comparison.classical_of_eq_mul hsetN hφ' hφ2 (continuousOn_const.mul hφ'.1) fun _ _ => rfl
  have hlow : ∀ x ∈ closure Ω, -μ * φ x ≤ θ x := by
    obtain ⟨hC, hc, D, hDc, hDeq, hL, hB⟩ := hcl (-μ)
    refine Ch05.le_of_isClassicalSub_of_isClassicalSuper hsetN (g := fun _ => 1)
      continuousOn_const (fun _ _ => one_pos) ⟨hC, hc, D, hDc, hDeq, fun x hx => ?_,
        fun x hx => (hB x hx).le⟩ (Ch05.isClassicalSuper_of_classical hθcl) hθpos'
    rw [Ch05.nonDivergenceOp_change_c _ _ _ m']
    have h1 := hL x hx
    have h2 : 0 < -μ * φ x := mul_pos (by linarith) (hφpos x (subset_closure hx))
    have h3 : -μ * φ x ≤ -μ := by nlinarith [hφ1 x hx]
    have h4 : -μ * φ x * (μ + -μ * φ x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le (by linarith)
    nlinarith
  have hup : ∀ x ∈ closure Ω, θ x ≤ (-μ / κ) * φ x := by
    obtain ⟨hC, hc, D, hDc, hDeq, hL, hB⟩ := hcl (-μ / κ)
    refine Ch05.le_of_isClassicalSub_of_isClassicalSuper hsetN (g := fun _ => 1)
      continuousOn_const (fun _ _ => one_pos) (Ch05.isClassicalSub_of_classical hθcl)
      ⟨hC, hc, D, hDc, hDeq, fun x hx => ?_, fun x hx => (hB x hx).ge⟩
      fun x hx => mul_pos (div_pos (by linarith) hκ) (hφpos x hx)
    rw [Ch05.nonDivergenceOp_change_c _ _ _ m']
    have h1 := hL x hx
    have h2 : 0 < -μ / κ * φ x := mul_pos (div_pos (by linarith) hκ) (hφpos x (subset_closure hx))
    have h3 : -μ ≤ -μ / κ * φ x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ]
      nlinarith [hφκ x hx]
    have h4 : 0 ≤ -μ / κ * φ x * (μ + -μ / κ * φ x) := mul_nonneg h2.le (by linarith)
    nlinarith
  exact fun x hx => ⟨hlow x (subset_closure hx), hup x (subset_closure hx)⟩

/-- **Lam–Lou, Theorem 5.2.5, part 2** (p. 104): the second conjunct of the statement
`lamlou_thm_5_2_5`. -/
theorem lamlou_thm_5_2_5_part2_internal {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω)
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) {m : EuclideanSpace ℝ (Fin N) → ℝ}
    (hm : ∃ K : ℝ≥0, HolderOnWith K α m Ω) :
    0 < ∫ x in Ω, m x →
      (∀ d : ℝ, 0 < d → ∃ θ : EuclideanSpace ℝ (Fin N) → ℝ, (IsObliqueClassicalSubequilibrium Ω (fun
          _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun x s _
              => s * (m x - s)) θ ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) θ) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀ x ∈
                Ω, δ ≤ θ x)) ∧
      ∀ θ : ℝ → EuclideanSpace ℝ (Fin N) → ℝ, (∀ d : ℝ, 0 < d → (IsObliqueClassicalSubequilibrium Ω
          (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun x => -inwardUnitNormal Ω x) 0 (fun
              x s _ => s * (m x - s)) (θ d) ∧
        IsObliqueClassicalSuperequilibrium Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 0 (fun
            x => -inwardUnitNormal Ω x) 0 (fun x s _ => s * (m x - s)) (θ d)) ∧ (∃ δ : ℝ, 0 < δ ∧ ∀
                x ∈ Ω, δ ≤ θ d x)) →
        TendstoUniformlyOn θ (fun _ => ⨍ x in Ω, m x) atTop Ω := by
  intro hint
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hcpt : IsCompact (closure Ω) := hΩb.isBounded.isCompact_closure
  obtain ⟨x₀, hx₀⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hA := setAverage_pos_of_integral_pos hΩ hint
  set A : ℝ := ⨍ x in Ω, m x with hAdef
  obtain ⟨μ1, hμ1⟩ := exists_neumann_mu1 hΩ hα hm
  have h19 := lamlou_prop_1_3_19 hΩ hα hα1 hm
  have hneg : ∀ d : ℝ, 0 < d → μ1 d < 0 := fun d hd => by
    linarith [(h19.1 d hd _ (hμ1 d hd)).2]
  refine ⟨fun d hd => ?_, fun θ hθ => ?_⟩
  · obtain ⟨θ, h1, h2, -, -, -⟩ := lamlou_thm_5_2_2_ii hΩ hα hα1 hm hd (hμ1 d hd) (hneg d hd)
    exact ⟨θ, h1, h2⟩
  have hφex : ∀ d : ℝ, 0 < d → ∃ φ : EuclideanSpace ℝ (Fin N) → ℝ,
      IsObliqueStrongSolution Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m
        (fun x => -inwardUnitNormal Ω x) 0 φ (fun x => μ1 d * φ x) ∧
      ∀ x ∈ closure Ω, 0 < φ x := fun d hd => by
    obtain ⟨φ, h1, h2, -⟩ := hμ1 d hd
    exact ⟨φ, h1, h2⟩
  choose! φ hφ hφpos using hφex
  have hbdd : ∀ d : ℝ, 0 < d → BddAbove (φ d '' Ω) := fun d hd =>
    (hcpt.bddAbove_image (hφ d hd).1).mono (image_mono subset_closure)
  have hSpos : ∀ d : ℝ, 0 < d → 0 < sSup (φ d '' Ω) := fun d hd =>
    lt_of_lt_of_le (hφpos d hd x₀ (subset_closure hx₀)) (le_csSup (hbdd d hd) ⟨x₀, hx₀, rfl⟩)
  set φ1 : ℝ → EuclideanSpace ℝ (Fin N) → ℝ := fun d x => (sSup (φ d '' Ω))⁻¹ * φ d x
    with hφ1def
  have hφ1 : ∀ d : ℝ, 0 < d → IsObliqueStrongSolution Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 m (fun x => -inwardUnitNormal Ω x) 0
      (φ1 d) (fun x => μ1 d * φ1 d x) := fun d hd => by
    have h := PrincipalEigen.IsObliqueStrongSolution.const_mul (hφ d hd) (sSup (φ d '' Ω))⁻¹
    have e : (fun x => μ1 d * φ1 d x) = fun x => (sSup (φ d '' Ω))⁻¹ * (μ1 d * φ d x) := by
      funext x
      simp only [hφ1def]
      ring
    rw [e]
    exact h
  have hφ1pos : ∀ d : ℝ, 0 < d → ∀ x ∈ closure Ω, 0 < φ1 d x := fun d hd x hx =>
    mul_pos (inv_pos.2 (hSpos d hd)) (hφpos d hd x hx)
  have hφ1le : ∀ d : ℝ, 0 < d → ∀ x ∈ Ω, φ1 d x ≤ 1 := fun d hd x hx => by
    simp only [hφ1def]
    rw [inv_mul_le_iff₀ (hSpos d hd), mul_one]
    exact le_csSup (hbdd d hd) ⟨x, hx, rfl⟩
  have hφ1sup : ∀ d : ℝ, 0 < d → sSup (φ1 d '' Ω) = 1 := fun d hd => by
    have e : φ1 d '' Ω = (sSup (φ d '' Ω))⁻¹ • (φ d '' Ω) := by
      rw [← Set.image_smul, Set.image_image]
      rfl
    rw [e, Real.sSup_smul_of_nonneg (inv_nonneg.2 (hSpos d hd).le), smul_eq_mul,
      inv_mul_cancel₀ (hSpos d hd).ne']
  have hconv := (h19.2.2 μ1 φ1 hμ1 hφ1 (fun d hd x hx => hφ1pos d hd x (subset_closure hx))
    hφ1sup).2.1
  have hμlim := (h19.2.1 μ1 hμ1).2
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set η : ℝ := min (1 / 2) (ε / (4 * (A + 1))) with hηdef
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη2 : η ≤ 1 / 2 := min_le_left _ _
  have hηε : η * (4 * (A + 1)) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  have h1 := (Metric.tendstoUniformlyOn_iff.1 hconv) η hη
  have h2 := (Metric.tendsto_nhds.1 hμlim) η hη
  filter_upwards [h1, h2, eventually_gt_atTop 0] with d hd1 hd2 hd x hx
  have hφκ : ∀ y ∈ Ω, 1 - η ≤ φ1 d y := fun y hy => by
    have := hd1 y (subset_closure hy)
    rw [Real.dist_eq] at this
    linarith [(abs_lt.1 this).2]
  obtain ⟨hlo, hhi⟩ := eigen_bounds hΩ hα hα1 hm hd (hneg d hd) (hφ1 d hd) (hφ1pos d hd)
    (hφ1le d hd) (by linarith : (0 : ℝ) < 1 - η) hφκ (hθ d hd).1 (hθ d hd).2 x hx
  have hμd := hd2
  rw [Real.dist_eq] at hμd
  have hs1 : A - η < -μ1 d := by linarith [(abs_lt.1 hμd).2]
  have hs2 : -μ1 d < A + η := by linarith [(abs_lt.1 hμd).1]
  have hφx1 := hφ1le d hd x hx
  have hμneg := hneg d hd
  have hφx2 := hφκ x hx
  rw [Real.dist_eq, abs_lt]
  have k1 : η * A + η ≤ ε / 4 := by linarith
  have k2 : η * ε ≤ ε / 2 := by nlinarith
  constructor
  · have hθu : θ d x ≤ -μ1 d / (1 - η) := by
      calc θ d x ≤ (-μ1 d / (1 - η)) * φ1 d x := hhi
        _ ≤ (-μ1 d / (1 - η)) * 1 :=
            mul_le_mul_of_nonneg_left hφx1 (div_nonneg (by linarith) (by linarith))
        _ = -μ1 d / (1 - η) := mul_one _
    have hq : -μ1 d / (1 - η) < A + ε := by
      rw [div_lt_iff₀ (by linarith)]
      nlinarith
    linarith
  · have hθl : -μ1 d * (1 - η) ≤ θ d x :=
      le_trans (mul_le_mul_of_nonneg_left hφx2 (by linarith)) hlo
    have h3 : (A - η) * (1 - η) < -μ1 d * (1 - η) := mul_lt_mul_of_pos_right hs1 (by linarith)
    have e : (A - η) * (1 - η) = A - (η * A + η) + η * η := by ring
    nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch05b

end
