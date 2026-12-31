/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogLower
public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PMapLim
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222

/-!
# The competitive sandwich: the upper point (internal)

Lam–Lou §2.3, system (2.35) divided by `τ`. Let `(θ, 0)` be a fixed
point of the period map (the semi-trivial state of the first species), `Θ` its periodic
extension (`Θ = u_0` on `Ω̄ × [0, 1]` for the solution `u` with data `(θ, 0)`), and let `ψ > 0` be
a periodic strong eigenfunction of `ψ_t − d_1 Δψ − σ_1 (m − Θ) ψ = μ ψ` (Neumann, period `1`) with
`μ < 0` (instability of `(Θ, 0)` for the second species).

`NeuSys.snd_sub`: if `a ≥ θ` is liftable with `a − θ ≤ ρ`, `σ_1 ρ e^{C} ≤ −μ/2`
(`C` the Lipschitz exponent of `PMapLim.lipC`) and `σ_1 δψ ≤ −μ/2`, then `z = (a, δψ(·, 0))` lies
in `D` and the second component of `pmap z` is `≥ δψ(·, 0)`. Proof: the first component of the
solution from `z` lies below the solution from `(a, 0)` (competitive comparison), which is within
`ρ e^{C}` of `Θ` (Lipschitz dependence); hence `δψ` is a subsolution of the second equation
(`v(m − u_0 − v) − δψ(m − Θ) − μδψ ≥ κ (v − δψ)` with
`κ = σ_1 (m − Θ − η − v − δψ)`, `η = ρ e^{C}`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.snd_sub`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- `e^{c t} ≤ e^{c}` for `c ≥ 0`, `t ≤ 1`. -/
theorem exp_mul_le_exp {c t : ℝ} (hc : 0 ≤ c) (ht : t ≤ 1) :
    Real.exp (c * t) ≤ Real.exp c := by
  refine Real.exp_le_exp.2 ?_
  nlinarith

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The upper point of the competitive sandwich.** See the module docstring. -/
theorem snd_sub (hc : CompCoef Ω σ m) {θ : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hΘ : ∀ (T' : ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (B : ℝ), 1 ≤ T' →
      P.Sol σ m 0 T' u →
      (∀ i (y : closure Ω), u i (y, 0) = (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y) →
      (∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T', 0 ≤ u i X ∧ u i X ≤ B) →
      ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X = u 0 X)
    {μ : ℝ} {ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 1)) 0
      (fun X => σ 1 * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 ψ (fun X => μ * ψ X))
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < ψ X) :
    ∃ ψ₀ : C(closure Ω, ℝ), (∀ y, ψ₀ y = ψ (y, 0)) ∧ ψ₀ ∈ P.L 1 ∧
      ∀ (a : C(closure Ω, ℝ)) (R ρ δ : ℝ), a ∈ P.L 0 → (∀ y, θ y ≤ a y) →
        (∀ y, a y - θ y ≤ ρ) → 0 ≤ ρ → 0 < δ → 0 ≤ R →
        (∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R) → (∀ y, a y ≤ R) →
        (∀ X ∈ closure Ω ×ˢ Icc 0 1, δ * ψ X ≤ R) →
        σ 1 * (ρ * lipC σ R) ≤ -μ / 2 →
        (∀ X ∈ closure Ω ×ˢ Icc 0 1, σ 1 * (δ * ψ X) ≤ -μ / 2) →
        (![a, δ • ψ₀] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
          ∀ y, δ * ψ₀ y ≤ P.pmap σ m ![a, δ • ψ₀] 1 y := by
  have hψc : ContinuousOn ψ (closure Ω ×ˢ Icc 0 1) := hψ.2.1.1
  have hper := Ch02Qual.eq_one_closure hψc hψ.2.2.2
  set ψ₀ : C(closure Ω, ℝ) := ⟨fun y => ψ ((y : EuclideanSpace ℝ (Fin N)), 0),
    hψc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun y => ⟨y.2, le_rfl, zero_le_one⟩⟩ with hψ₀
  have hL : ψ₀ ∈ P.L 1 := mem_liftSet_of_strong (P.set 1 one_pos)
    (fun X hX => ⟨(P.heq 1 X ⟨hX.1, mem_univ _⟩).1, (P.heq 1 X ⟨hX.1, mem_univ _⟩).2⟩) hψ
    (fun y => rfl)
  refine ⟨ψ₀, fun y => rfl, hL, fun a R ρ δ ha hθa haθ hρ hδ hR hmR haR hδR hρμ hδμ => ?_⟩
  have hθ0 : ∀ y, 0 ≤ θ y := (P.mem_D.1 hθ 0).2
  set z : Fin 2 → C(closure Ω, ℝ) := ![a, δ • ψ₀] with hz
  have hzD : z ∈ P.D := by
    refine P.mem_D.2 fun i => ?_
    fin_cases i
    · exact ⟨ha, fun y => (hθ0 y).trans (hθa y)⟩
    · refine ⟨(P.L 1).smul_mem δ hL, fun y => ?_⟩
      have := hψpos ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩
      change 0 ≤ δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0)
      positivity
  set za : Fin 2 → C(closure Ω, ℝ) := ![a, 0] with hza
  have hzaD : za ∈ P.D := by
    refine P.mem_D.2 fun i => ?_
    fin_cases i
    · exact ⟨ha, fun y => (hθ0 y).trans (hθa y)⟩
    · exact ⟨by simp [hza], fun _ => by simp [hza]⟩
  refine ⟨hzD, fun y => ?_⟩
  -- the three solutions on `[0, 1]`
  have hzR : ∀ i y, z i y ≤ R := fun i y => by
    fin_cases i
    · exact haR y
    · change δ * ψ ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ R
      exact hδR _ ⟨y.2, le_rfl, zero_le_one⟩
  have hzaR : ∀ i y, za i y ≤ R := fun i y => by
    fin_cases i
    · exact haR y
    · simpa [hza] using hR
  have hθR : ∀ i y, (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y ≤ R := fun i y => by
    fin_cases i
    · exact (hθa y).trans (haR y)
    · simpa using hR
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR hmR hzD hzR
  obtain ⟨U, hU, hU0, hUb⟩ := P.exists_sol' hc le_rfl hR hmR hzaD hzaR
  obtain ⟨V, hV, hV0, hVb⟩ := P.exists_sol' hc le_rfl hR hmR hθ hθR
  have hΘV := hΘ 1 V R le_rfl hV hV0 hVb
  have ou := bound_open hmR hb
  have oU := bound_open hmR hUb
  have oV := bound_open hmR hVb
  -- `u_0 ≤ U_0`
  have hcmp := IsCompSol.compete P.hyp hU hu hc.hσ (fun X hX => ⟨(oU X hX).1, (oU X hX).2.1,
    (ou X hX).2.1⟩) (fun X hX => ⟨(ou X hX).2.2 0, (oU X hX).2.2 1⟩) (fun x hx => by
      rw [hu0 0 ⟨x, hx⟩, hU0 0 ⟨x, hx⟩, hu0 1 ⟨x, hx⟩, hU0 1 ⟨x, hx⟩]
      refine ⟨le_rfl, ?_⟩
      simp only [hz, hza, Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousMap.zero_apply]
      exact ((P.mem_D.1 hzD 1).2 ⟨x, hx⟩))
  -- `|U_0 − Θ| ≤ ρ e^C`
  have hlip := IsCompSol.abs_sub_le P.hyp hU hV hc.hσ (fun X hX => ⟨(oU X hX).1, (oU X hX).2.1,
    (oV X hX).2.1⟩) (fun X hX k => ⟨(oU X hX).2.2 k, (oV X hX).2.2 k⟩) hρ (fun k x hx => by
      rw [hU0 k ⟨x, hx⟩, hV0 k ⟨x, hx⟩]
      fin_cases k
      · simp only [hza, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
        rw [abs_of_nonneg (by linarith [hθa ⟨x, hx⟩])]
        exact haθ ⟨x, hx⟩
      · simpa [hza] using hρ)
  set η := ρ * lipC σ R with hη
  have hcoef : 0 ≤ 2 * ((|σ 0| + |σ 1|) * (4 * |R|)) := by positivity
  have hu0Θ : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, u 0 X ≤ Θ X + η := by
    intro X hX
    have hX' : X ∈ closure Ω ×ˢ Icc 0 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have h1 := (hcmp X.1 hX'.1 X.2 hX'.2).1
    have h2 := hlip 0 X.1 hX'.1 X.2 hX'.2
    have h3 : Real.exp (2 * ((|σ 0| + |σ 1|) * (4 * |R|)) * (X.2 - 0)) ≤ lipC σ R :=
      exp_mul_le_exp hcoef (by linarith [hX'.2.2])
    have h4 : ρ * Real.exp (2 * ((|σ 0| + |σ 1|) * (4 * |R|)) * (X.2 - 0)) ≤ η :=
      mul_le_mul_of_nonneg_left h3 hρ
    have h5 := (abs_le.1 (h2.trans h4)).2
    have e : Θ X = V 0 X := hΘV X hX'
    rw [e]
    have : U 0 (X.1, X.2) = U 0 X := rfl
    have : u 0 (X.1, X.2) = u 0 X := rfl
    have : V 0 (X.1, X.2) = V 0 X := rfl
    linarith
  -- the subsolution `δψ`
  obtain ⟨Cψ, hCψ⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hψc
  have hw := isSrcSol_congr_bdry ((isSrcSol_of_periodicStrong hψ).smul δ)
    (p' := ptOf (P.β 1)) (p0' := p0Of (P.γ 1)) fun X hX =>
      ⟨(P.heq 1 X ⟨hX.1, mem_univ _⟩).1.symm, (P.heq 1 X ⟨hX.1, mem_univ _⟩).2.symm⟩
  have hv := (hu 1).sub hw
  have hσ1 : 0 ≤ σ 1 := hc.hσ 1
  have hge := IsSrcSol.ge_of_lin (P.hyp 1) hv
    (κ := fun X => σ 1 * (m X - Θ X - η - u 1 X - δ * ψ X))
    (M := |σ 1| * (R + R + |η| + R + R)) (r := 0) (fun X hX => ?_) (fun X hX => ?_) le_rfl
    (fun x hx => ?_)
  · have h1 := hge y y.2 1 ⟨zero_le_one, le_rfl⟩
    rw [P.pmap_eq hc hzD le_rfl hu hu0 hb 1 y]
    have e : ψ₀ y = ψ ((y : EuclideanSpace ℝ (Fin N)), 1) := hper y y.2
    rw [e]
    linarith
  · obtain ⟨h1, h2, -⟩ := ou X hX
    have hX' : X ∈ closure Ω ×ˢ Icc 0 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have hΘX : 0 ≤ Θ X ∧ Θ X ≤ R := by rw [hΘV X hX']; exact hVb 0 X hX'
    have hψX := (hψpos X hX').le
    have hδψ := hδR X hX'
    have h0 : 0 ≤ δ * ψ X := by positivity
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h2 1
    have hηa := le_abs_self η
    have hηb := neg_abs_le η
    rw [abs_le] at *
    constructor <;> linarith
  · have hX' : X ∈ closure Ω ×ˢ Icc 0 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have hψX := (hψpos X hX').le
    have hv0 : 0 ≤ u 1 X := (ou X hX).2.2 1
    have hw0 : 0 ≤ δ * ψ X := by positivity
    have hδμX := hδμ X hX'
    have hA : 0 ≤ σ 1 * u 1 X * (Θ X + η - u 0 X) :=
      mul_nonneg (mul_nonneg hσ1 hv0) (by linarith [hu0Θ X hX])
    have hB : 0 ≤ δ * ψ X * (-μ - σ 1 * η - σ 1 * (δ * ψ X)) :=
      mul_nonneg hw0 (by linarith)
    have key : σ 1 * u 1 X * (m X - u 0 X - u 1 X) - δ * (μ * ψ X + σ 1 * (m X - Θ X) * ψ X) -
        σ 1 * (m X - Θ X - η - u 1 X - δ * ψ X) * (u 1 X - δ * ψ X - 0) =
        σ 1 * u 1 X * (Θ X + η - u 0 X) + δ * ψ X * (-μ - σ 1 * η - σ 1 * (δ * ψ X)) := by
      ring
    simp only [compSrc]
    linarith
  · rw [hu0 1 ⟨x, hx⟩]
    simp [hz, hψ₀]

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
