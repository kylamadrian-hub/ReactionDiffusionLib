/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Existence
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.ZeroExt
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.TimeCutoff
public import ReactionDiffusionLib.ParabolicOblique.GradNorm
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm
import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinIVPZeroInitial

/-!
# Interior-in-time `W^{1,2}_q` estimate (internal)

Let `u` solve the homogeneous oblique problem `u_t = A u` with `B u − g ∈ W̊^{0,1}_q` on
`(0, T) × Ω`, where the boundary datum `g` vanishes for `t > T/4` (Krylov form, the output of the
IVP theorem (B) with `f = 0`). With the cut-off `m = cutUp (T/4) (T/2)`, `w = m(t) u` has zero
initial value, solves `w_t − A w = m' u` and `B w ∈ W̊^{0,1}_q`, so the zero-initial estimate
(A)(ii) gives `‖w_t‖ + ‖D²w‖ + ‖Dw‖ + ‖w‖ ≤ N ‖m' u‖` in `L_q((0, T) × Ω)`, with `N`
independent of `u` (`interior_bound`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.interior_bound`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique
open scoped ENNReal NNReal

variable {N : ℕ}

/-- The zero lift class datum. -/
theorem isLiftClassG_zero {p : ℝ≥0∞} (Q : Set (ℝ × (Fin N → ℝ))) :
    IsLiftClassG p Q ((halfSpace N (0 : ℝ)).indicator fun _ => (0 : ℂ))
      ((halfSpace N (0 : ℝ)).indicator fun _ => (0 : ℂ))
      (fun _ => (halfSpace N (0 : ℝ)).indicator fun _ => (0 : ℂ)) := by
  have e : ((halfSpace N (0 : ℝ)).indicator fun _ => (0 : ℂ)) = fun _ => 0 := by
    ext z; simp
  rw [e]
  refine ⟨MemLp.zero', MemLp.zero', fun _ => MemLp.zero', fun _ _ => 0, fun _ => contDiff_const,
    by simp, by simp, fun i => by simp⟩

/-- **Interior-in-time bound.** See the module docstring. -/
theorem interior_bound {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {κ K δ θ : ℝ} {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ}
    {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ} {cK : ℝ × (Fin N → ℝ) → ℝ}
    {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
    (H : IVPHyp hN Ω κ K δ θ aK bK cK β γ) (hΩ : IsOpen Ω) {q : ℝ} (hq : 1 < q) {T : ℝ}
    (hT : 0 < T) :
    ∃ Nc : ℝ≥0, ∀ (u ut : ℝ × (Fin N → ℝ) → ℂ) (ux : Fin N → ℝ × (Fin N → ℝ) → ℂ)
      (uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ) (g : ℝ × (Fin N → ℝ) → ℂ),
      IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux uxx →
      (∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
        ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
          (cK z : ℂ) * u z + 0) →
      IsW01pZero (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})
        (fun z => ∑ i, (β i z : ℂ) * ux i z + (γ z : ℂ) * u z - g z) →
      (∀ z : ℝ × (Fin N → ℝ), T / 4 < z.1 → g z = 0) →
      eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * u z) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
        eLpNorm (gradNorm fun i z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z)
          (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
        eLpNorm (hessNorm fun i j z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z)
          (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) +
        eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ut z +
            ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z) (ENNReal.ofReal q)
          (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) ≤
        Nc * eLpNorm (fun z => ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z)
          (ENNReal.ofReal q) (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  have hp : 1 < ENNReal.ofReal q := ENNReal.one_lt_ofReal.2 hq
  obtain ⟨Na, -, hest⟩ := parabolic_obliqueRobin_ivp_zeroInitial N hN hp ENNReal.ofReal_lt_top
    H.hΩ H.hκ H.hK H.hδ H.hθ aK bK cK β γ H.ha_symm H.ha_ell H.ha_uc H.hb_meas H.hb_bdd
    H.hc_meas H.hc_bdd H.hβ_lipx H.hβ_holt H.hβ_bdd H.hγ_lipx H.hγ_holt H.hγ_bdd H.hobl T hT
  refine ⟨Na, fun u ut ux uxx g hu hpde hbc hg => ?_⟩
  have hab : T / 4 < T / 2 := by linarith
  obtain ⟨C, hC⟩ := exists_cutUp_bound hab
  have hm := contDiff_cutUp (T / 4) (T / 2)
  have hm0 : ∀ t < T / 4, cutUp (T / 4) (T / 2) t = 0 := fun t ht => cutUp_of_le hab ht.le
  set Q := parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T} with hQ
  have hQm : MeasurableSet Q := by
    have : Q = cylST Ω 0 T := by
      ext z
      simp only [hQ, cylST, parabolicCyl, halfSpace, mem_inter_iff, mem_ofPred_eq]
      rw [show ((0 : ℝ) : WithBot ℝ) < (z.1 : WithBot ℝ) ↔ 0 < z.1 from WithBot.coe_lt_coe]
      tauto
    rw [this]; exact measurableSet_cylST hΩ 0 T
  have hzi := isW12pZeroInitial_timeMul (T := T) hΩ (by linarith : (0 : ℝ) < T / 4) hm hm0 hC hu
  -- boundary condition of `w`
  have hbw : IsW01pZero (ENNReal.ofReal q) Q (fun z => ∑ i, (β i z : ℂ) *
      ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) +
        (γ z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * u z) - (fun _ => (0 : ℂ)) z) := by
    have h := IVP.IsW01pZero.timeMul hQm hm (fun z _ => (hC z.1).1) hbc
    convert h using 1
    ext z
    have hmg : (cutUp (T / 4) (T / 2) z.1 : ℂ) * g z = 0 := by
      rcases le_or_gt z.1 (T / 4) with h1 | h1
      · rw [cutUp_of_le hab h1]; simp
      · rw [hg z h1, mul_zero]
    beta_reduce
    rw [mul_sub, hmg, sub_zero, sub_zero, mul_add, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by ring
    · ring
  have h := hest _ _ _ _ hzi (fun _ => 0) (fun _ => 0) (fun _ => fun _ => 0)
    (isLiftClassG_zero _) hbw
  -- the source of `w`
  have hsrc : (fun z => ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ut z +
      ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z) -
      (∑ i, ∑ j, (aK z i j : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z) +
        ∑ i, (bK i z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) +
        (cK z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * u z)))
      =ᵐ[volume.restrict Q] fun z => ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z := by
    filter_upwards [hpde] with z hz
    rw [hz]
    have e1 : ∑ i, ∑ j, (aK z i j : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z) =
        (cutUp (T / 4) (T / 2) z.1 : ℂ) * ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have e2 : ∑ i, (bK i z : ℂ) * ((cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) =
        (cutUp (T / 4) (T / 2) z.1 : ℂ) * ∑ i, (bK i z : ℂ) * ux i z := by
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [e1, e2]
    ring
  rw [eLpNorm_congr_ae hsrc] at h
  have hg0 : eLpNorm (gradNorm fun (_ : Fin N) (_ : ℝ × (Fin N → ℝ)) => (0 : ℂ))
      (ENNReal.ofReal q) (volume.restrict Q) = 0 := by
    rw [show (gradNorm fun (_ : Fin N) (_ : ℝ × (Fin N → ℝ)) => (0 : ℂ)) = 0 from
      funext fun z => by simp [gradNorm]]
    simp
  simp only [hg0, eLpNorm_fun_zero, add_zero] at h
  calc _ = eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ut z +
          ((deriv (cutUp (T / 4) (T / 2)) z.1 : ℝ) : ℂ) * u z)
          (ENNReal.ofReal q) (volume.restrict Q) +
        eLpNorm (hessNorm fun i j z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * uxx i j z)
          (ENNReal.ofReal q)
          (volume.restrict Q) +
        eLpNorm (gradNorm fun i z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * ux i z) (ENNReal.ofReal q)
          (volume.restrict Q) +
        eLpNorm (fun z => (cutUp (T / 4) (T / 2) z.1 : ℂ) * u z) (ENNReal.ofReal q)
          (volume.restrict Q) := by ring
    _ ≤ _ := h

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end
