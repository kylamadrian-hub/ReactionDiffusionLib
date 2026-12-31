/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.SourceBridge
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.StrongClass
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolCompact
public import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVPZeroInitial
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InitTrace
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.InteriorKrylov
import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces

/-!
# The zero-initial solution with a real source (internal)

Under an `EvolSetting` on `(0, T)` and for a real source
`F ∈ L_q((0, T) × Ω)` (Krylov form), the zero-initial theorem
`parabolic_obliqueRobin_ivp_zeroInitial` (boundary datum `0`) gives `w ∈ W̊^{1,2}_q` with
`w_t = A w + F`, `B w ∈ W̊^{0,1}_q` and `‖w‖_{W^{1,2}_q} ≤ N ‖F‖_q`, `N` independent of `F`.
`exists_zeroInitial_source` adds what the periodic resolvent needs:
* the continuous representative `W` on `Ω̄ × [0, T]`, with `W(·, 0) = 0` (`InitTrace`) and
  `Im W = 0` (the imaginary part is a class solution with zero initial value);
* `Re W` is a strong solution of `u_t − a^{ij} D_{ij} u − b^i D_i u − c u = Re F` on
  `Ω × (0, T]`, with a spatial gradient continuous on `Ω̄ × [0, T]` and the classical boundary
  condition (`krylov_bridge_source`);
* the boundary expression of `w` agrees a.e. with a function continuous on `Ω̄ × [0, T]`
  vanishing on `∂Ω × (0, T]` (the datum of `IsLift`, for `mem_liftSet_of_shift`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.pde_smul_source`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Param.exists_zeroInitial_source`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Param

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

variable {N : ℕ}

/-- The PDE with a source is preserved by a complex factor (the source is multiplied too). -/
theorem pde_smul_source {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ} {μ : Measure (ℝ × (Fin N → ℝ))}
    {u ut F : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ} (c : ℂ)
    (hpde : ∀ᵐ z ∂μ, ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
      (cK z : ℂ) * u z + F z) :
    ∀ᵐ z ∂μ, (c • ut) z = ∑ i, ∑ j, (aK z i j : ℂ) * (c • uxx) i j z +
      ∑ i, (bK i z : ℂ) * (c • ux) i z + (cK z : ℂ) * (c • u) z + (c • F) z := by
  filter_upwards [hpde] with z hz
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [hz]
  have e1 : ∑ i, ∑ j, (aK z i j : ℂ) * (c * uxx i j z) =
      c * ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have e2 : ∑ i, (bK i z : ℂ) * (c * ux i z) = c * ∑ i, (bK i z : ℂ) * ux i z := by
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1, e2]
  ring

variable {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The zero-initial solution with a real source.** See the module docstring. -/
theorem exists_zeroInitial_source
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0) :
    ∃ Na : ℝ≥0, ∀ F : ℝ × (Fin N → ℝ) → ℂ,
      MemLp F (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) →
      (∀ z, (F z).im = 0) →
      ∃ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
        (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (U : EuclideanSpace ℝ (Fin N) × ℝ → ℂ),
        IsW12pZeroInitial (ENNReal.ofReal q) Ω T u ut ux uxx ∧
        (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
          ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
            (cK z : ℂ) * u z + F z) ∧
        IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - (fun _ => (0 : ℂ)) z) ∧
        ContinuousOn U (closure Ω ×ˢ Icc 0 T) ∧
        U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∘ toTimeFirst ∧
        (∀ x ∈ closure Ω, U (x, 0) = 0) ∧
        (∀ X ∈ closure Ω ×ˢ Icc 0 T, (U X).im = 0) ∧
        LamLou.IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 T) a b c
          (fun X => (F (toTimeFirst X)).re) (fun X => (U X).re) ∧
        (∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
          ContinuousOn Du (closure Ω ×ˢ Icc 0 T) ∧
          (∀ X ∈ Ω ×ˢ Ioc 0 T, HasFDerivAt (fun y => (U (y, X.2)).re) (Du X) X.1) ∧
          ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, Du X (p X) + p0 X * (U X).re = 0) ∧
        (∃ G : EuclideanSpace ℝ (Fin N) × ℝ → ℂ, ContinuousOn G (closure Ω ×ˢ Icc 0 T) ∧
          (∀ X ∈ frontier Ω ×ˢ Ioc 0 T, G X = 0) ∧
          (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z) ∘ toTimeFirst
            =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] G) ∧
        eLpNorm ut (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm (hessNorm uxx) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm (gradNorm ux) (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
          eLpNorm u (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
          Na * eLpNorm F (ENNReal.ofReal q)
            (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  have hT := S.hT
  have H := S.ivp
  have hq1 : 1 < q := by linarith [S.hq, (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
  have hp : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.2 hq1
  obtain ⟨Na, hex, hest⟩ := parabolic_obliqueRobin_ivp_zeroInitial N hN hp ENNReal.ofReal_lt_top
    H.hΩ H.hκ H.hK H.hδ H.hθ aK bK cK β γ H.ha_symm H.ha_ell H.ha_uc H.hb_meas H.hb_bdd
    H.hc_meas H.hc_bdd H.hβ_lipx H.hβ_holt H.hβ_bdd H.hγ_lipx H.hγ_holt H.hγ_bdd H.hobl T hT
  refine ⟨Na, fun F hF hFre => ?_⟩
  obtain ⟨u, ut, ux, uxx, hzi, hpde, hbc, -⟩ := hex F hF (fun _ => 0) (fun _ => 0)
    (fun _ => fun _ => 0) (isLiftClassG_zero _)
  have hu := hzi.1
  -- the continuous representative and the bridge
  have hG0 : ContinuousOn (fun _ : EuclideanSpace ℝ (Fin N) × ℝ => (0 : ℂ))
      (closure Ω ×ˢ Ioo 0 T) := continuousOn_const
  obtain ⟨U, hUc, hUae, hstr, Du, hDuc, hDd, hBc, hR, hRc, hR0, hRae⟩ :=
    krylov_bridge_source hN S.hΩ2 S.hΩα S.hΩ S.hΩb S.hq hT S.ha S.hb S.hc S.hβ S.hγ S.hpc
      S.hp0c hu hpde hG0 (fun _ _ => rfl) (ae_of_all _ fun _ => rfl) hbc
  have hUae' : U =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] u ∘ toTimeFirst :=
    ae_restrict_of_ae_restrict_of_subset (prod_mono subset_rfl Ioo_subset_Ioc_self) hUae
  have hU0 : ∀ x ∈ closure Ω, U (x, 0) = 0 :=
    eq_zero_of_isW12pZeroInitial S.hΩ2 S.hΩ S.hΩb S.hq hT hzi hUc hUae'
  -- the imaginary part
  obtain ⟨hx, hW⟩ := hbc.exists_with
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
  obtain ⟨U', hU'c, hU'ae, hstr', Du', hDu'c, hDd', hBc', hI, hIc, hI0, hIae⟩ :=
    krylov_bridge_source hN S.hΩ2 S.hΩα S.hΩ S.hΩb S.hq hT S.ha S.hb S.hc S.hβ S.hγ S.hpc
      S.hp0c (hu.const_smul (-Complex.I)) (pde_smul_source (-Complex.I) hpde) hG0
      (fun _ _ => rfl) (ae_of_all _ fun _ => rfl) hbc''
  have hEq : EqOn U' (fun X => -Complex.I * U X) (closure Ω ×ˢ Icc 0 T) := by
    refine eqOn_closure_of_ae_eq S.hΩ hT hU'c (continuousOn_const.mul hUc) ?_
    have h1 := ae_restrict_of_ae_restrict_of_subset
      (prod_mono subset_rfl Ioo_subset_Ioc_self) hU'ae
    filter_upwards [h1, hUae'] with X hX1 hX2
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hX1 hX2 ⊢
    rw [hX1, hX2]
  have hre : ∀ X ∈ closure Ω ×ˢ Icc 0 T, (U' X).re = (U X).im := fun X hX => by
    rw [hEq hX]; simp
  have hFI : ∀ X : EuclideanSpace ℝ (Fin N) × ℝ,
      (((-Complex.I) • F) (toTimeFirst X)).re = 0 := fun X => by
    simp [hFre]
  have hsol' : IsEvolSol Ω a b p c p0 0 T (fun X => (U' X).re) :=
    isEvolSol_of_strong (by linarith [S.hq]) (Complex.continuous_re.comp_continuousOn hU'c)
      hstr' (ae_of_all _ fun X => hFI X) (hDu'c.mono (prod_mono subset_rfl Ioc_subset_Icc_self))
      hDd' hBc'
  have hzero := IsEvolSol.eqOn S.evol hsol' IsEvolSol.zero (fun x hx => by
    rw [hre (x, 0) ⟨hx, le_rfl, hT.le⟩, hU0 x hx]; simp)
  have hIm : ∀ X ∈ closure Ω ×ˢ Icc 0 T, (U X).im = 0 := by
    intro X hX
    have := hzero X.1 hX.1 X.2 hX.2
    rw [← hre X hX]
    simpa using this
  -- the estimate
  have hsrc : (fun z => ut z - (∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z +
      ∑ i, (bK i z : ℂ) * ux i z + (cK z : ℂ) * u z))
      =ᵐ[volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})] F := by
    filter_upwards [hpde] with z hz
    rw [hz]; ring
  have h := hest u ut ux uxx hzi (fun _ => 0) (fun _ => 0) (fun _ => fun _ => 0)
    (isLiftClassG_zero _) hbc
  rw [eLpNorm_congr_ae hsrc] at h
  have hg0 : eLpNorm (ParabolicOblique.gradNorm fun (_ : Fin N) (_ : ℝ × (Fin N → ℝ)) => (0 : ℂ))
      (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) = 0 := by
    rw [show (ParabolicOblique.gradNorm fun (_ : Fin N) (_ : ℝ × (Fin N → ℝ)) => (0 : ℂ)) = 0 from
      funext fun z => by simp [ParabolicOblique.gradNorm]]
    simp
  simp only [hg0, eLpNorm_fun_zero, add_zero] at h
  refine ⟨u, ut, ux, uxx, U, hzi, hpde, hbc, hUc, hUae, hU0, hIm, hstr,
    ⟨Du, hDuc, hDd, hBc⟩, ⟨fun X => (hR X : ℂ) + Complex.I * (hI X : ℂ),
    (Complex.continuous_ofReal.comp_continuousOn hRc).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hIc)),
    fun X hX => by simp [hR0 X hX, hI0 X hX], ?_⟩, h⟩
  filter_upwards [hRae, hIae] with X h1 h2
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 ⊢
  rw [← h1, ← h2]
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]

end ReactionDiffusionLib.LamLou.Internal.Ch02Param

end
