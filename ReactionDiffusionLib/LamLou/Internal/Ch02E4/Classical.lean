/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
public import ReactionDiffusionLib.LamLou.Ch02.IsCompetitionNeumannSolution
public import Mathlib.Topology.MetricSpace.Holder
public import Mathlib.Algebra.Order.ToIntervalMod
public import ReactionDiffusionLib.LamLou.Internal.InteriorRegularity.Holder
import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Regularity
import ReactionDiffusionLib.LamLou.Internal.Ch02E4.VeryWeak
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Transfer
import TauCeti.Topology.MetricSpace.Holder

/-!
# Periodic strong solutions are classical solutions (internal)

Lam–Lou, §2.3: Theorems 2.3.1 and 2.3.2 need the semi-trivial periodic states `(0, ṽ)` and
`(ũ, 0)`, obtained as periodic strong solutions of the logistic equation, to be classical
solutions of (2.35) for `t ≥ 0`. Let `Θ` be a continuous, `1`-periodic periodic
strong solution of `Θ_t − DΔΘ = cΘ` on `Ω × (0, 1]` with the Neumann condition, where `c` and
`Θ` are `1/3`-Hölder on `Ω × ℝ`. Then:

* `Θ` is a very weak solution of `Θ_t − DΔΘ = cΘ` near every point of `Ω × ℝ`
  (`isLocVeryWeakHeat_of_periodic`); the source `cΘ` is locally Hölder (products of bounded
  Hölder functions on small balls), so interior Schauder regularity
  (`ParabolicSchauder.isC21On_of_isLocVeryWeakHeat`) gives `Θ ∈ C^{2,1}(Ω × ℝ)` and the equation
  pointwise;
* the Neumann condition on `∂Ω × (0, 1]` extends to `∂Ω × (0, ∞)` by periodicity: the
  periodic extension of the spatial gradient is continuous since `DΘ(x, 0) = DΘ(x, 1)`
  (uniqueness of derivatives and periodicity of `Θ`, then continuity up to `∂Ω`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.exists_grad_periodic`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.classical_of_periodicStrong`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.isCompetitionNeumannSolution_zero_left`
* `ReactionDiffusionLib.LamLou.Internal.Ch02E4.isCompetitionNeumannSolution_zero_right`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02E4

open Set Metric Filter Topology TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `toIocMod 1 0 t` differs from `t` by an integer. -/
theorem periodic_toIocMod {u : E × ℝ → ℝ} (hup : ∀ x t, u (x, t + 1) = u (x, t)) (x : E)
    (t : ℝ) : u (x, toIocMod one_pos 0 t) = u (x, t) := by
  have hp : Function.Periodic (fun s => u (x, s)) 1 := fun s => hup x s
  rw [← self_sub_toIocDiv_zsmul]
  exact hp.sub_zsmul_eq _

/-- **Periodic extension of the spatial gradient.** If `u` is `1`-periodic in time and `Du` is
continuous on `Ω̄ × [0, 1]` and the spatial derivative of `u` on `Ω × [0, 1]`, then the periodic
extension `(x, t) ↦ Du(x, t mod 1)` (with `t mod 1 ∈ (0, 1]`) is continuous on `Ω̄ × ℝ` and the
spatial derivative of `u` on `Ω × ℝ`. -/
theorem exists_grad_periodic {Ω : Set E} {u : E × ℝ → ℝ}
    (hup : ∀ x t, u (x, t + 1) = u (x, t)) {Du : E × ℝ → E →L[ℝ] ℝ}
    (hDc : ContinuousOn Du (closure Ω ×ˢ Icc 0 1))
    (hDd : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 1, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) :
    ∃ Dv : E × ℝ → E →L[ℝ] ℝ, ContinuousOn Dv (closure Ω ×ˢ univ) ∧
      (∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => u (y, X.2)) (Dv X) X.1) ∧
      ∀ X : E × ℝ, Dv X = Du (X.1, toIocMod one_pos 0 X.2) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hm0 : ∀ t ∈ Icc (0 : ℝ) 1, MapsTo (fun x => (x, t)) (closure Ω) (closure Ω ×ˢ Icc 0 1) :=
    fun t ht x hx => ⟨hx, ht⟩
  have hD01 : ∀ x ∈ closure Ω, Du (x, 0) = Du (x, 1) := by
    refine EqOn.of_subset_closure (fun x hx => ?_)
      (hDc.comp (continuous_id.prodMk continuous_const).continuousOn (hm0 0 h0))
      (hDc.comp (continuous_id.prodMk continuous_const).continuousOn (hm0 1 h1))
      subset_closure subset_rfl
    have e1 := hDd (x, 0) ⟨hx, h0⟩
    have e2 := hDd (x, 1) ⟨hx, h1⟩
    refine (e1.congr_of_eventuallyEq ?_).unique e2
    filter_upwards with y
    simpa using hup y 0
  set Dv : E × ℝ → E →L[ℝ] ℝ := fun X => Du (X.1, toIocMod one_pos 0 X.2) with hDv
  have heq : EqOn Dv Du (closure Ω ×ˢ Icc 0 1) := by
    intro X hX
    rcases eq_or_lt_of_le hX.2.1 with h | h
    · have e : toIocMod one_pos (0 : ℝ) X.2 = 1 := by
        rw [toIocMod_eq_iff]
        exact ⟨⟨by norm_num, by norm_num⟩, -1, by rw [← h]; simp⟩
      simp only [hDv, e]
      rw [← hD01 X.1 hX.1, h]
    · have e : toIocMod one_pos (0 : ℝ) X.2 = X.2 :=
        (toIocMod_eq_self one_pos).2 ⟨h, by simpa using hX.2.2⟩
      simp only [hDv, e]
  refine ⟨Dv, ?_, fun X hX => ?_, fun X => rfl⟩
  · refine Ch02Eig.continuousOn_univ_of_periodic isClosed_closure one_pos
      (hDc.congr heq) fun x _ t => ?_
    simp only [hDv, toIocMod_add_right]
  · have hmem := toIocMod_mem_Ioc one_pos (0 : ℝ) X.2
    rw [zero_add] at hmem
    have h := hDd (X.1, toIocMod one_pos 0 X.2) ⟨hX.1, Ioc_subset_Icc_self hmem⟩
    have e : (fun y => u (y, toIocMod one_pos 0 X.2)) = fun y => u (y, X.2) :=
      funext fun y => periodic_toIocMod hup y X.2
    rw [e] at h
    exact h

/-- **The Neumann boundary inequality `B Θ ≤ 0` for all positive times**, by periodicity. -/
theorem isSub_Ioi_of_periodic {Ω : Set E} {u : E × ℝ → ℝ}
    (huc : ContinuousOn u (closure Ω ×ˢ univ)) (hup : ∀ x t, u (x, t + 1) = u (x, t))
    (h : IsParabolicClassicalBoundarySubsolution Ω (Icc 0 1) (Ioc 0 1)
      (fun X => -inwardUnitNormal Ω X.1) 0 (fun _ => 0) u) :
    IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 u := by
  obtain ⟨-, Du, hDc, hDd, hb⟩ := h
  obtain ⟨Dv, hDvc, hDvd, hDv⟩ := exists_grad_periodic hup hDc hDd
  refine ⟨huc.mono (prod_mono subset_rfl (subset_univ _)), Dv,
    hDvc.mono (prod_mono subset_rfl (subset_univ _)), fun X hX => hDvd X ⟨hX.1, trivial⟩,
    fun X hX => ?_⟩
  have hmem := toIocMod_mem_Ioc one_pos (0 : ℝ) X.2
  rw [zero_add] at hmem
  have := hb (X.1, toIocMod one_pos 0 X.2) ⟨hX.1, hmem⟩
  simp only [Pi.zero_apply, zero_mul, add_zero] at this ⊢
  rw [hDv]
  exact this

/-- **The Neumann boundary inequality `B Θ ≥ 0` for all positive times**, by periodicity. -/
theorem isSuper_Ioi_of_periodic {Ω : Set E} {u : E × ℝ → ℝ}
    (huc : ContinuousOn u (closure Ω ×ˢ univ)) (hup : ∀ x t, u (x, t + 1) = u (x, t))
    (h : IsParabolicClassicalBoundarySupersolution Ω (Icc 0 1) (Ioc 0 1)
      (fun X => -inwardUnitNormal Ω X.1) 0 (fun _ => 0) u) :
    IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 u := by
  obtain ⟨-, Du, hDc, hDd, hb⟩ := h
  obtain ⟨Dv, hDvc, hDvd, hDv⟩ := exists_grad_periodic hup hDc hDd
  refine ⟨huc.mono (prod_mono subset_rfl (subset_univ _)), Dv,
    hDvc.mono (prod_mono subset_rfl (subset_univ _)), fun X hX => hDvd X ⟨hX.1, trivial⟩,
    fun X hX => ?_⟩
  have hmem := toIocMod_mem_Ioc one_pos (0 : ℝ) X.2
  rw [zero_add] at hmem
  have := hb (X.1, toIocMod one_pos 0 X.2) ⟨hX.1, hmem⟩
  simp only [Pi.zero_apply, zero_mul, add_zero] at this ⊢
  rw [hDv]
  exact this

/-- A function `α`-Hölder on a ball of radius at most `1` is bounded and `α`-Hölder there. -/
theorem isBddHolderOn_ball {f : E × ℝ → ℝ} {X : E × ℝ} {r : ℝ} (hr : r ≤ 1) {K α : ℝ≥0}
    (hf : HolderOnWith K α f (ball X r)) :
    InteriorRegularity.IsBddHolderOn α (ball X r) f := by
  refine InteriorRegularity.IsBddHolderOn.of_bound (A := |f X| + K) (fun Y hY => ?_) hf
  have hr0 : 0 ≤ r := dist_nonneg.trans (mem_ball.1 hY).le
  have h1 := hf.dist_le_mul_rpow_of_mem_ball hY
  have h2 : r ^ (α : ℝ) ≤ 1 := Real.rpow_le_one hr0 hr α.coe_nonneg
  have h3 : (K : ℝ) * r ^ (α : ℝ) ≤ K := by
    simpa using mul_le_mul_of_nonneg_left h2 K.coe_nonneg
  rw [Real.dist_eq] at h1
  have := abs_sub_abs_le_abs_sub (f Y) (f X)
  linarith

/-- **Interior regularity and the Neumann condition for periodic strong solutions.** Let `Θ`
be a continuous, `1`-periodic periodic strong solution of `Θ_t − DΔΘ = cΘ` (Neumann) with
`D > 0`, and let `c`, `Θ` be `1/3`-Hölder on `Ω × ℝ`, `c` continuous and `1`-periodic on
`Ω × ℝ`. Then `Θ` is continuous on `Ω̄ × [0, ∞)`, `Θ ∈ C^{2,1}(Ω × (0, ∞))`,
`Θ_t − DΔΘ = cΘ` holds at every point of `Ω × (0, ∞)`, and `∂_n Θ = 0` on `∂Ω × (0, ∞)`. -/
theorem classical_of_periodicStrong {Ω : Set E} (hΩ : IsOpen Ω) {D : ℝ} (hD : 0 < D)
    {c Θ : E × ℝ → ℝ} (hc : ContinuousOn c (Ω ×ˢ univ))
    (hcp : ∀ x ∈ Ω, ∀ t, c (x, t + 1) = c (x, t))
    (hch : ∃ K : ℝ≥0, HolderOnWith K (1 / 3) c (Ω ×ˢ univ))
    (hΘc : ContinuousOn Θ (closure Ω ×ˢ univ)) (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t))
    (hΘh : ∃ K : ℝ≥0, HolderOnWith K (1 / 3) Θ (Ω ×ˢ univ))
    (hs : IsPeriodicParabolicStrongSolution Ω 1 (fun _ => D • (1 : Matrix (Fin N) (Fin N) ℝ))
      0 c (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0)) :
    ContinuousOn Θ (closure Ω ×ˢ Ici 0) ∧ IsC21On (Ω ×ˢ Ioi 0) Θ ∧
      (∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), deriv (fun s => Θ (X.1, s)) X.2 -
        nonDivergenceOp (fun _ => D • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0)
          (fun _ => 0) (fun y => Θ (y, X.2)) X.1 = c X * Θ X) ∧
      IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
        (fun X => -inwardUnitNormal Ω X.1) 0 0 Θ ∧
      IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
        (fun X => -inwardUnitNormal Ω X.1) 0 0 Θ := by
  have hU : IsOpen (Ω ×ˢ (univ : Set ℝ)) := hΩ.prod isOpen_univ
  have hΘU : ContinuousOn Θ (Ω ×ˢ univ) :=
    hΘc.mono (prod_mono subset_closure subset_rfl)
  have hvw := isLocVeryWeakHeat_of_periodic hΩ hs.1 hΘU hΘp hc hcp
  obtain ⟨Kc, hKc⟩ := hch
  obtain ⟨KΘ, hKΘ⟩ := hΘh
  have hfh : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∃ r : ℝ, 0 < r ∧ ∃ K α : ℝ≥0, 0 < α ∧
      HolderOnWith K α (fun X => c X * Θ X) (ball X r) := by
    intro X hX
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hU X hX
    set r := min r₀ 1
    have hr : 0 < r := lt_min hr₀ one_pos
    have hsub : ball X r ⊆ Ω ×ˢ univ := (ball_subset_ball (min_le_left _ _)).trans hball
    obtain ⟨C, -, -, hC⟩ := (isBddHolderOn_ball (min_le_right _ _) (hKc.mono hsub)).mul
      (isBddHolderOn_ball (min_le_right _ _) (hKΘ.mono hsub))
    exact ⟨r, hr, _, 1 / 3, by norm_num, hC⟩
  obtain ⟨hC21, heq⟩ := ParabolicSchauder.isC21On_of_isLocVeryWeakHeat hU hD hΘU
    (hc.mul hΘU) hfh hvw
  have hsubI : Ω ×ˢ Ioi (0 : ℝ) ⊆ Ω ×ˢ univ := prod_mono subset_rfl (subset_univ _)
  refine ⟨hΘc.mono (prod_mono subset_rfl (subset_univ _)),
    ⟨hΩ.prod isOpen_Ioi, hC21.2.1.mono hsubI, fun X hX => hC21.2.2.1 X (hsubI hX),
      hC21.2.2.2.mono hsubI⟩, fun X hX => ?_,
    isSub_Ioi_of_periodic hΘc hΘp hs.2.1, isSuper_Ioi_of_periodic hΘc hΘp hs.2.2.1⟩
  rw [Ch02Thm232.nonDivergenceOp_smul_one]
  exact heq X (hsubI hX)

/-- `nonDivergenceOp` of the zero function vanishes. -/
theorem nonDivergenceOp_zero (k : ℝ) (t : ℝ) (x : E) :
    nonDivergenceOp (fun _ => k • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0) (fun _ => 0)
      (fun y => (0 : E × ℝ → ℝ) (y, t)) x = 0 := by
  rw [Ch02Thm232.nonDivergenceOp_smul_one]
  simp

/-- The zero function satisfies the Neumann boundary inequality `B 0 ≤ 0`. -/
theorem isSub_zero (Ω : Set E) :
    IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 (0 : E × ℝ → ℝ) :=
  ⟨continuousOn_const, fun _ => 0, continuousOn_const, fun _ _ => hasFDerivAt_const _ _,
    fun _ _ => by simp⟩

/-- The zero function satisfies the Neumann boundary inequality `B 0 ≥ 0`. -/
theorem isSuper_zero (Ω : Set E) :
    IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 (0 : E × ℝ → ℝ) :=
  ⟨continuousOn_const, fun _ => 0, continuousOn_const, fun _ _ => hasFDerivAt_const _ _,
    fun _ _ => by simp⟩

/-- The zero function is of class `C^{2,1}` on the open set `Ω × (0, ∞)`. -/
theorem isC21On_zero {Ω : Set E} (hΩ : IsOpen Ω) : IsC21On (Ω ×ˢ Ioi 0) (0 : E × ℝ → ℝ) := by
  refine ⟨hΩ.prod isOpen_Ioi, contDiffOn_const, fun X _ => ?_, ?_⟩
  · simp only [Pi.zero_apply, fderiv_fun_const]
    exact differentiableAt_const _
  · simp only [Pi.zero_apply, fderiv_fun_const]
    simpa using continuousOn_const

/-- **`(0, Θ)` is a classical solution of (2.35)** if `Θ` is a classical solution of
`Θ_t − d₂ΔΘ = Θ(m − Θ)` for `t > 0` with the Neumann condition. -/
theorem isCompetitionNeumannSolution_zero_left {Ω : Set E} (hΩ : IsOpen Ω) {τ d₁ d₂ : ℝ}
    {m Θ : E × ℝ → ℝ} (hc : ContinuousOn Θ (closure Ω ×ˢ Ici 0)) (h21 : IsC21On (Ω ×ˢ Ioi 0) Θ)
    (heq : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), deriv (fun s => Θ (X.1, s)) X.2 -
      nonDivergenceOp (fun _ => d₂ • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0)
        (fun _ => 0) (fun y => Θ (y, X.2)) X.1 = Θ X * (m X - Θ X))
    (hsub : IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 Θ)
    (hsup : IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 Θ) :
    IsCompetitionNeumannSolution Ω τ d₁ d₂ m 0 Θ := by
  refine ⟨continuousOn_const, hc, isC21On_zero hΩ, h21, fun X hX => ⟨?_, ?_⟩, isSub_zero Ω,
    isSuper_zero Ω, hsub, hsup⟩
  · rw [nonDivergenceOp_zero]
    simp
  · rw [heq X hX]
    simp

/-- **`(Θ, 0)` is a classical solution of (2.35)** if `Θ` is a classical solution of
`τΘ_t − d₁ΔΘ = Θ(m − Θ)` for `t > 0` with the Neumann condition. -/
theorem isCompetitionNeumannSolution_zero_right {Ω : Set E} (hΩ : IsOpen Ω) {τ d₁ d₂ : ℝ}
    {m Θ : E × ℝ → ℝ} (hc : ContinuousOn Θ (closure Ω ×ˢ Ici 0)) (h21 : IsC21On (Ω ×ˢ Ioi 0) Θ)
    (heq : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), τ * deriv (fun s => Θ (X.1, s)) X.2 -
      nonDivergenceOp (fun _ => d₁ • (1 : Matrix (Fin N) (Fin N) ℝ)) (fun _ => 0)
        (fun _ => 0) (fun y => Θ (y, X.2)) X.1 = Θ X * (m X - Θ X))
    (hsub : IsParabolicClassicalBoundarySubsolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 Θ)
    (hsup : IsParabolicClassicalBoundarySupersolution Ω (Ioi 0) (Ioi 0)
      (fun X => -inwardUnitNormal Ω X.1) 0 0 Θ) :
    IsCompetitionNeumannSolution Ω τ d₁ d₂ m Θ 0 := by
  refine ⟨hc, continuousOn_const, h21, isC21On_zero hΩ, fun X hX => ⟨?_, ?_⟩, hsub, hsup,
    isSub_zero Ω, isSuper_zero Ω⟩
  · rw [heq X hX]
    simp
  · rw [nonDivergenceOp_zero]
    simp

end ReactionDiffusionLib.LamLou.Internal.Ch02E4

end
