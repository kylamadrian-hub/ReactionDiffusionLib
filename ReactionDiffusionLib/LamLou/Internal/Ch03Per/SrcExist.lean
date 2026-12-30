/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcBridge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Existence
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Translate
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InitTrace
import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVP
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.LiftOps
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.CrossQ

/-!
# Existence for the source class from a lift (internal)

The source version of `Ch02Evol.exists_isEvolSol_of_lift`: under the hypotheses of the sealed
IVP theorem (B) (`IVPHyp`) and a lift `v` of the initial value (`IsLift`), for every source
`f ∈ L_q((0, T) × Ω)` the IVP solution `u` (Krylov class) has a continuous representative `U`
with `Re U ∈ IsSrcSol Ω a b p c p0 0 T (Re f ∘ toTimeFirst)` and `Re U(·, 0) = Re V(·, 0)`
(`exists_isSrcSol_of_lift`). For a real source `F` continuous on `Ω̄ × [0, T]` the time-first
source `f = F ∘ toSpaceFirst` is in every `L_q` (`memLp_srcOf`), and with the zero lift this
gives zero-initial source solutions (`exists_isSrcSol_zero`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_isSrcSol_of_lift`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_isSrcSol_zero`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open scoped ENNReal NNReal

variable {N : ℕ}

/-- The time-first complex source of a real space-first source. -/
def srcOf (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) : ℂ :=
  (F (toSpaceFirst z) : ℂ)

@[simp] theorem srcOf_toTimeFirst_re (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ)
    (X : EuclideanSpace ℝ (Fin N) × ℝ) : (srcOf F (toTimeFirst X)).re = F X := by
  simp [srcOf]

theorem norm_srcOf (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (z : ℝ × (Fin N → ℝ)) :
    ‖srcOf F z‖ = |F (toSpaceFirst z)| := by
  simp [srcOf]

/-- `F ∘ toSpaceFirst ∈ L_q` of the cylinder for `F` continuous on `Ω̄ × [0, T]`. -/
theorem memLp_srcOf {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {T : ℝ} {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 T)) (q : ℝ≥0∞) :
    MemLp (srcOf F) q (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQ
  have hQm : MeasurableSet Q := measurableSet_cyl hΩ T
  have : IsFiniteMeasure (volume.restrict Q) :=
    isFiniteMeasure_restrict.2 (volume_cyl_ne_top hΩ hΩb T)
  have hmaps : MapsTo toSpaceFirst Q (closure Ω ×ˢ Icc 0 T) := by
    intro z hz
    have : toSpaceFirst z ∈ toTimeFirst ⁻¹' Q := by
      simp only [mem_preimage, toSpaceFirst]
      exact hz
    rw [hQ, preimage_toTimeFirst_cyl] at this
    exact ⟨subset_closure this.1, Ioo_subset_Icc_self this.2⟩
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) T) :=
    hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF
  have hc : ContinuousOn (srcOf F) Q :=
    Complex.continuous_ofReal.comp_continuousOn
      (hF.comp continuous_toSpaceFirst.continuousOn hmaps)
  refine MemLp.of_bound (hc.aestronglyMeasurable hQm) C ?_
  refine (ae_restrict_mem hQm).mono fun z hz => ?_
  simp only [srcOf, Complex.norm_real]
  exact hC _ (hmaps hz)

/-- **Existence for the source class from a lift.** See the module docstring. -/
theorem exists_isSrcSol_of_lift {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    (hL : IsLift Ω β γ q T v vt vx vxx V) {f : ℝ × (Fin N → ℝ) → ℂ}
    (hf : MemLp f (ENNReal.ofReal q)
      (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}))) :
    ∃ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + f z) ∧
      ContinuousOn U (closure Ω ×ˢ Icc 0 T) ∧
      U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst ∧
      IsSrcSol Ω a b p c p0 0 T (fun X => (f (toTimeFirst X)).re) (fun X => (U X).re) ∧
      ∀ x ∈ closure Ω, U (x, 0) = V (x, 0) := by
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
    hNc f hf g v vt vx vxx hL.sob hBv
  obtain ⟨U, hUc, hUae, hsol, -⟩ := isSrcSol_of_krylov hN hΩ2 hΩα hΩ hΩb hq hT ha hb hc hβ hγ
    hpc hp0c hu hpde hGc hG0 hgae hbc
  refine ⟨u, ut, ux, uxx, U, hu, hpde, hUc, hUae, hsol, fun x hx => ?_⟩
  have hW := eq_zero_of_isW12pZeroInitial hΩ2 hΩ hΩb hq hT hzi (W := fun X => U X - V X)
    (hUc.sub hL.cont) ?_ x hx
  · exact sub_eq_zero.1 hW
  · have hUae' := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae
    filter_upwards [hUae', hL.ae] with X h1 h2
    simp only [Function.comp_apply, Pi.sub_apply] at h1 h2 ⊢
    rw [h1, h2]

/-- **Zero-initial source solutions**: for `F` continuous on `Ω̄ × [0, T]` there is
`u ∈ IsSrcSol Ω a b p c p0 0 T F` with `u(·, 0) = 0`. -/
theorem exists_isSrcSol_zero {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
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
    {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 T)) :
    ∃ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsSrcSol Ω a b p c p0 0 T F u ∧
      ∀ x ∈ closure Ω, u (x, 0) = 0 := by
  obtain ⟨-, -, -, -, U, -, -, -, -, hsol, h0⟩ := exists_isSrcSol_of_lift H hΩ2 hΩα hΩ hΩb hq
    hT ha hb hc hβ hγ hpc hp0c (IsLift.zero (Ω := Ω) (β := β) (γ := γ) (q := q) (T := T))
    (memLp_srcOf hΩ hΩb hF _)
  refine ⟨fun X => (U X).re, ?_, fun x hx => by simp [h0 x hx]⟩
  simpa only [srcOf_toTimeFirst_re] using hsol

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
