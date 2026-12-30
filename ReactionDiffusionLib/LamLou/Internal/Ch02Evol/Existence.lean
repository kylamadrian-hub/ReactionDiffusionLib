/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.SolBridge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InitTrace
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVP

/-!
# Existence for the evolution operator from the IVP theorem (B) (internal)

`IVPHyp` bundles the hypotheses of the sealed IVP theorem (B)
`ParabolicOblique.parabolic_obliqueRobin_ivp` on Krylov-side (time-first) coefficients
`aK, bK, cK, β, γ` on `ℝ × Ω`. Given a lift `v ∈ W^{1,2}_q((0, T) × Ω)` (`IsLift`: continuous
representative `V`, classical boundary condition), the IVP solution with `f = 0` and boundary
datum `g = β · D v + γ v` (so that `B v − g = 0 ∈ W̊^{0,1}_q`; no converse trace lemma is needed)
gives a solution `u` in the class
`IsEvolSol Ω a b p c p0 0 T` with `u(·, 0) = Re V(·, 0)` (`exists_isEvolSol_of_lift`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.IVPHyp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.IsLift`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.exists_isEvolSol_of_lift`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal NNReal

/-- **Hypotheses of the IVP theorem (B)** (`parabolic_obliqueRobin_ivp`), on Krylov-side
(time-first, all times) coefficients. -/
structure IVPHyp {N : ℕ} (hN : 0 < N) (Ω : Set (EuclideanSpace ℝ (Fin N))) (κ K δ θ : ℝ)
    (a : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ) (b : Fin N → ℝ × (Fin N → ℝ) → ℝ)
    (c : ℝ × (Fin N → ℝ) → ℝ) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ) (γ : ℝ × (Fin N → ℝ) → ℝ) :
    Prop where
  hΩ : IsC11Domain hN Ω
  hκ : 0 < κ ∧ κ < 1
  hK : 0 ≤ K
  hδ : 0 < δ
  hθ : 1 / 2 < θ ∧ θ ≤ 1
  ha_symm : ∀ z ∈ parabolicCyl Ω ⊥, ∀ i j, a z i j = a z j i
  ha_ell : ∀ z ∈ parabolicCyl Ω ⊥, ∀ ξ : Fin N → ℝ,
    κ * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a z i j * ξ i * ξ j ∧
      ∑ i, ∑ j, a z i j * ξ i * ξ j ≤ κ⁻¹ * ∑ i, ξ i ^ 2
  ha_uc : ∀ i j, UniformContinuousOn (fun z => a z i j) (parabolicCyl Ω ⊥)
  hb_meas : ∀ i, AEMeasurable (b i) (volume.restrict (parabolicCyl Ω ⊥))
  hb_bdd : ∀ i, ∀ z ∈ parabolicCyl Ω ⊥, |b i z| ≤ K
  hc_meas : AEMeasurable c (volume.restrict (parabolicCyl Ω ⊥))
  hc_bdd : ∀ z ∈ parabolicCyl Ω ⊥, |c z| ≤ K
  hβ_lipx : ∀ i, ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    |β i (t, WithLp.ofLp x) - β i (t, WithLp.ofLp y)| ≤ L * dist x y
  hβ_holt : ∀ i, ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
    |β i (t, WithLp.ofLp x) - β i (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ
  hβ_bdd : ∀ i, ∀ z ∈ closure (parabolicCyl Ω ⊥), |β i z| ≤ K
  hγ_lipx : ∃ L : ℝ≥0, ∀ t : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
    |γ (t, WithLp.ofLp x) - γ (t, WithLp.ofLp y)| ≤ L * dist x y
  hγ_holt : ∃ L : ℝ≥0, ∀ t s : ℝ, ∀ x ∈ closure Ω,
    |γ (t, WithLp.ofLp x) - γ (s, WithLp.ofLp x)| ≤ L * |t - s| ^ θ
  hγ_bdd : ∀ z ∈ closure (parabolicCyl Ω ⊥), |γ z| ≤ K
  hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
    δ ≤ |∑ i, β i (t, WithLp.ofLp x) * c1OutwardNormal hN Ω x i|

variable {N : ℕ}

/-- **Lift of an initial value** (time-first Krylov data, `q`, interval `(0, T)`): a tuple
`v ∈ W^{1,2}_q((0, T) × Ω)` with a representative `V` continuous on `Ω̄ × [0, T]` (its initial
value is `V(·, 0)`), whose boundary expression `β · D v + γ v` agrees a.e. with a function
continuous on `Ω̄ × (0, T)` that vanishes on `∂Ω × (0, T)` (the classical boundary condition). -/
structure IsLift (Ω : Set (EuclideanSpace ℝ (Fin N))) (β : Fin N → ℝ × (Fin N → ℝ) → ℝ)
    (γ : ℝ × (Fin N → ℝ) → ℝ) (q T : ℝ) (v vt : ℝ × (Fin N → ℝ) → ℂ)
    (vx : Fin N → ℝ × (Fin N → ℝ) → ℂ) (vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ)
    (V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ) : Prop where
  sob : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) v vt vx vxx
  cont : ContinuousOn V (closure Ω ×ˢ Icc 0 T)
  ae : V =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] v ∘ toTimeFirst
  bc : ∃ Gt : EuclideanSpace ℝ (Fin N) × ℝ → ℂ, ContinuousOn Gt (closure Ω ×ˢ Ioo 0 T) ∧
    (∀ X ∈ frontier Ω ×ˢ Ioo 0 T, Gt X = 0) ∧
    (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z) ∘ toTimeFirst
      =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Gt

/-- The zero function is in `W̊^{0,1}_p(Q)`. -/
theorem isW01pZero_zero {p : ℝ≥0∞} (Q : Set (ℝ × (Fin N → ℝ))) :
    IsW01pZero p Q (fun _ => 0) := by
  refine ⟨MemLp.zero', fun _ _ => 0, fun _ _ => 0, fun _ => MemLp.zero',
    fun _ => ⟨contDiff_const, HasCompactSupport.zero, by simp⟩, by simp, fun i => ?_⟩
  simp


/-- **Existence from a lift.** See the module docstring. -/
theorem exists_isEvolSol_of_lift {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {κ K δ θ : ℝ} {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
    (H : IVPHyp hN Ω κ K δ θ aK bK cK β γ)
    (hΩ2 : EllipticPDE.IsC2Domain hN Ω) {α : ℝ≥0} (hΩα : IsC2AlphaDomain hN Ω α)
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : (N : ℝ) + 2 < q) {T : ℝ}
    (hT : 0 < T)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (ha : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i j, aK (toTimeFirst X) i j = a X i j)
    (hb : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i, bK i (toTimeFirst X) = b X i)
    (hc : ∀ X ∈ Ω ×ˢ Ioo 0 T, cK (toTimeFirst X) = c X)
    (hβ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, ∀ i, β i (toTimeFirst X) = p X i)
    (hγ : ∀ X ∈ closure Ω ×ˢ Icc 0 T, γ (toTimeFirst X) = p0 X)
    (hpc : ContinuousOn p (closure Ω ×ˢ Icc 0 T)) (hp0c : ContinuousOn p0 (closure Ω ×ˢ Icc 0 T))
    {v vt : ℝ × (Fin N → ℝ) → ℂ} {vx : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {vxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ} {V : EuclideanSpace ℝ (Fin N) × ℝ → ℂ}
    (hL : IsLift Ω β γ q T v vt vx vxx V) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsEvolSol Ω a b p c p0 0 T u ∧
      ∀ x ∈ closure Ω, u (x, 0) = (V (x, 0)).re := by
  have hp : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.2 (by linarith)
  obtain ⟨Nc, hNc⟩ := parabolic_obliqueRobin_ivp N hN hp ENNReal.ofReal_lt_top H.hΩ H.hκ H.hK
    H.hδ H.hθ aK bK cK β γ H.ha_symm H.ha_ell H.ha_uc H.hb_meas H.hb_bdd H.hc_meas H.hc_bdd
    H.hβ_lipx H.hβ_holt H.hβ_bdd H.hγ_lipx H.hγ_holt H.hγ_bdd H.hobl T hT
  obtain ⟨Gt, hGc, hG0, hgae⟩ := hL.bc
  set g : ℝ × (Fin N → ℝ) → ℂ := fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z with hg
  have hBv : IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
      (fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z) := by
    simp only [hg, sub_self]
    exact isW01pZero_zero _
  obtain ⟨u, ut, ux, uxx, hu, hpde, hbc, hzi, -, -⟩ :=
    hNc (fun _ => 0) MemLp.zero' g v vt vx vxx hL.sob hBv
  obtain ⟨U, hUc, hUae, hsol, -⟩ := isEvolSol_of_krylov hN hΩ2 hΩα hΩ hΩb hq hT ha hb hc hβ hγ
    hpc hp0c hu hpde hGc hG0 hgae hbc
  refine ⟨fun X => (U X).re, hsol, fun x hx => ?_⟩
  have hW := eq_zero_of_isW12pZeroInitial hΩ2 hΩ hΩb hq hT hzi (W := fun X => U X - V X)
    (hUc.sub hL.cont) ?_ x hx
  · rw [sub_eq_zero] at hW
    simp only [hW]
  · have hUae' := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae
    filter_upwards [hUae', hL.ae] with X h1 h2
    simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 ⊢
    rw [h1, h2]

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
