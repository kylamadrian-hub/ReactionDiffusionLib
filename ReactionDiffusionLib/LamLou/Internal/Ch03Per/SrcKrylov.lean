/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcExist
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolCompact
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InitTrace
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.LiftSol
import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVP
import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces

/-!
# Zero-initial source solutions in Krylov's class, with the classical boundary condition
(internal)

The source analogue of `Ch02Evol.lift_solution` for the zero initial value: under
`EvolSetting` on `(0, T)` and for a real source `F` continuous on `Ω̄ × [0, T]`, the IVP
solution `u` of theorem (B) with source `F` (zero lift, zero boundary datum) has a
continuous representative `U` with `Re U ∈ IsSrcSol … 0 T F`, `U(·, 0) = 0`, `Im U = 0` on
`Ω̄ × [0, T]` (the imaginary part solves the problem with source `0`; `IsSrcSol.eqOn`), and the
complex boundary expression `β · D u + γ u` agrees a.e. with a function continuous on
`Ω̄ × [0, T]` vanishing on `∂Ω × (0, T]` (`EvolSetting.src_solution`). These are the data
of a lift (`IsLift`) after a time translation.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.EvolSetting.src_solution`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
  {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
  {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ} {q T lam Λ k : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Zero-initial source solutions in Krylov's class.** See the module docstring. -/
theorem EvolSetting.src_solution
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    {F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hF : ContinuousOn F (closure Ω ×ˢ Icc 0 T)) :
    ∃ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx ∧
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + srcOf F z) ∧
      ContinuousOn U (closure Ω ×ˢ Icc 0 T) ∧
      U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst ∧
      IsSrcSol Ω a b p c p0 0 T F (fun X => (U X).re) ∧
      (∀ x ∈ closure Ω, U (x, 0) = 0) ∧
      (∀ X ∈ closure Ω ×ˢ Icc 0 T, (U X).im = 0) ∧
      ∃ Gc : EuclideanSpace ℝ (Fin N) × ℝ → ℂ, ContinuousOn Gc (closure Ω ×ˢ Icc 0 T) ∧
        (∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Gc X = 0) ∧
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z) ∘ toTimeFirst
          =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] Gc := by
  have H := S.ivp
  have hT := S.hT
  have hq := S.hq
  have hp : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.2 (by linarith)
  obtain ⟨Nc, hNc⟩ := parabolic_obliqueRobin_ivp N hN hp ENNReal.ofReal_lt_top H.hΩ H.hκ H.hK
    H.hδ H.hθ aK bK cK β γ H.ha_symm H.ha_ell H.ha_uc H.hb_meas H.hb_bdd H.hc_meas H.hc_bdd
    H.hβ_lipx H.hβ_holt H.hβ_bdd H.hγ_lipx H.hγ_holt H.hγ_bdd H.hobl T hT
  set f : ℝ × (Fin N → ℝ) → ℂ := srcOf F with hf
  have hfm := memLp_srcOf S.hΩ S.hΩb hF (ENNReal.ofReal q)
  have hBv : IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
      (fun z => ∑ i, (β i z : ℂ) * (0 : Fin N → ℝ × (Fin N → ℝ) → ℂ) i z +
        (γ z : ℂ) * (0 : ℝ × (Fin N → ℝ) → ℂ) z - (fun _ => (0 : ℂ)) z) := by
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, sub_zero]
    exact isW01pZero_zero _
  obtain ⟨u, ut, ux, uxx, hu, hpde, hbc, hzi, -, -⟩ :=
    hNc f hfm (fun _ => 0) 0 0 0 0 (IsW12pSobolev.zero _ _) hBv
  obtain ⟨U, hUc, hUae, hsol, hR, hRc, hR0, hRae⟩ := isSrcSol_of_krylov hN S.hΩ2 S.hΩα S.hΩ
    S.hΩb hq hT S.ha S.hb S.hc S.hβ S.hγ S.hpc S.hp0c hu hpde (Gt := fun _ => 0)
    continuousOn_const (fun _ _ => rfl) (ae_of_all _ fun _ => rfl) hbc
  have hzi' : IsW12pZeroInitial (ENNReal.ofReal q) Ω T u ut ux uxx := by
    simpa only [sub_zero] using hzi
  have hU0 : ∀ x ∈ closure Ω, U (x, 0) = 0 :=
    eq_zero_of_isW12pZeroInitial S.hΩ2 S.hΩ S.hΩb hq hT hzi' hUc
      (ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae)
  have hsol1 : IsSrcSol Ω a b p c p0 0 T F (fun X => (U X).re) := by
    simpa only [hf, srcOf_toTimeFirst_re] using hsol
  -- the imaginary part
  obtain ⟨hx, hW⟩ := IsW01pZero.exists_with hbc
  have hbc' := (hW.smul (-Complex.I)).isW01pZero
  have hbc'' : IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
      (fun z => ∑ i, (β i z : ℂ) * ((-Complex.I) • ux) i z +
        (γ z : ℂ) * ((-Complex.I) • u) z - (fun _ => (0 : ℂ)) z) := by
    convert hbc' using 1
    ext z
    simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_add, Finset.mul_sum, mul_zero]
    congr 1
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have hpde' : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
      ((-Complex.I) • ut) z = ∑ i, ∑ j, (aK z i j : ℂ) * ((-Complex.I) • uxx) i j z +
        ∑ i, (bK i z : ℂ) * ((-Complex.I) • ux) i z + (cK z : ℂ) * ((-Complex.I) • u) z +
        ((-Complex.I) • f) z := by
    filter_upwards [hpde] with z hz
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [hz]
    have e1 : ∑ i, ∑ j, (aK z i j : ℂ) * (-Complex.I * uxx i j z) =
        -Complex.I * ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, (bK i z : ℂ) * (-Complex.I * ux i z) =
        -Complex.I * ∑ i, (bK i z : ℂ) * ux i z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    ring
  obtain ⟨U', hU'c, hU'ae, hsol', hI, hIc, hI0, hIae⟩ := isSrcSol_of_krylov hN S.hΩ2 S.hΩα S.hΩ
    S.hΩb hq hT S.ha S.hb S.hc S.hβ S.hγ S.hpc S.hp0c (hu.const_smul (-Complex.I)) hpde'
    (Gt := fun _ => 0) continuousOn_const (fun _ _ => rfl) (ae_of_all _ fun _ => rfl) hbc''
  have hsol0 : IsSrcSol Ω a b p c p0 0 T (fun _ => 0) (fun X => (U' X).re) :=
    hsol'.congr_src fun X _ => by simp [hf, srcOf]
  have hIm : ∀ X ∈ closure Ω ×ˢ Icc 0 T, (U X).im = 0 := by
    have hEq : EqOn U' (fun X => -Complex.I * U X) (closure Ω ×ˢ Icc 0 T) := by
      refine eqOn_closure_of_ae_eq S.hΩ hT hU'c (continuousOn_const.mul hUc) ?_
      have h1 := ae_restrict_of_ae_restrict_of_subset
        (prod_mono subset_rfl Ioo_subset_Ioc_self) hU'ae
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae
      filter_upwards [h1, h2] with X hX1 hX2
      simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hX1 hX2 ⊢
      rw [hX1, hX2]
    have hre : ∀ X ∈ closure Ω ×ˢ Icc 0 T, (U' X).re = (U X).im := fun X hX => by
      rw [hEq hX]; simp
    have hzero := IsSrcSol.eqOn S.evol hsol0 IsSrcSol.zero (fun x hx => by
      rw [hre (x, 0) ⟨hx, le_rfl, hT.le⟩, hU0 x hx]; simp)
    intro X hX
    have := hzero X.1 hX.1 X.2 hX.2
    rw [← hre X hX]
    simpa using this
  refine ⟨u, ut, ux, uxx, U, hu, hpde, hUc, hUae, hsol1, hU0, hIm,
    fun X => (hR X : ℂ) + Complex.I * (hI X : ℂ),
    (Complex.continuous_ofReal.comp_continuousOn hRc).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hIc)),
    fun X hX => by simp [hR0 X hX, hI0 X hX], ?_⟩
  filter_upwards [hRae, hIae] with X h1 h2
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
