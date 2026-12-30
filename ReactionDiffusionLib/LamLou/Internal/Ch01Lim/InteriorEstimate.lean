/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorCommutator
public import ReactionDiffusionLib.ParabolicOblique.ObliqueRobinW12p
import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Estimate
import ReactionDiffusionLib.EllipticOblique.Internal.Damping.Lift
import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Reversal
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# The parabolic estimate for compactly supported `C^{2,1}` functions

Specialisation of estimate (ii) of the sealed
`ReactionDiffusionLib.ParabolicOblique.parabolic_obliqueRobin_W12p` to the setting of Lam–Lou,
Chapter 1 (`IsObliqueEllipticSetting`, time-independent coefficients) and to functions
`v ∈ C^{2,1}(ℝ^N × ℝ)` with compact support over a fixed compact `K ⊆ Ω`, lifted to Krylov's
carrier with time reversed (`kL`). The boundary operator is `β = χP`, `γ = 0`, with `P` a `C¹`
extension of `p` and `χ` a Lipschitz function equal to `1` on `∂Ω` and to `0` on `K`; then
`βⁱDᵢv ≡ 0`, so the boundary condition holds trivially, and the estimate reads
`‖v_t‖ + ‖D²v‖ + √λ‖Dv‖ + λ‖v‖ ≤ N₀ ‖kOp v − λv‖` (`L_p` norms on `ℝ × Ω`), for `λ ≥ λ₀`.

## Main statements

* `exists_step_estimate`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §1.1.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology MeasureTheory Metric TauCeti.PDE ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}

/-- The Lipschitz cut-off `min 1 (dist(x, K)/δ)`. -/
@[expose] noncomputable def chiCut (K : Set E) (δ : ℝ) (x : E) : ℝ :=
  min 1 (infDist x K / δ)

theorem chiCut_nonneg (K : Set E) {δ : ℝ} (hδ : 0 < δ) (x : E) : 0 ≤ chiCut K δ x :=
  le_min zero_le_one (div_nonneg infDist_nonneg hδ.le)

theorem chiCut_le_one (K : Set E) (δ : ℝ) (x : E) : chiCut K δ x ≤ 1 := min_le_left _ _

theorem chiCut_eq_zero {K : Set E} (δ : ℝ) {x : E} (hx : x ∈ K) : chiCut K δ x = 0 := by
  simp [chiCut, infDist_zero_of_mem hx]

theorem abs_chiCut_sub_le (K : Set E) {δ : ℝ} (hδ : 0 < δ) (x y : E) :
    |chiCut K δ x - chiCut K δ y| ≤ dist x y / δ := by
  have h1 : |infDist x K / δ - infDist y K / δ| ≤ dist x y / δ := by
    rw [← sub_div, abs_div, abs_of_pos hδ]
    exact div_le_div_of_nonneg_right (by
      have := (lipschitz_infDist_pt (s := K)).dist_le_mul x y
      simpa [Real.dist_eq] using this) hδ.le
  exact (abs_min_sub_min_le_max _ _ _ _).trans (by simpa using h1)

theorem chiCut_eq_one {K : Set E} (hK : K.Nonempty) {δ : ℝ} (hδ : 0 < δ) {x : E}
    (hx : x ∉ thickening δ K) : chiCut K δ x = 1 := by
  rw [mem_thickening_iff_infDist_lt hK, not_lt] at hx
  exact min_eq_left ((one_le_div hδ).2 hx)

/-- **The parabolic estimate for compactly supported `C^{2,1}` functions over `K`.** -/
theorem exists_step_estimate (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp_C1 : ∃ P : E → E, ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {q : ℝ≥0∞} (hq : 1 < q) (hq' : q < ∞) :
    ∃ lam0 : ℝ, 0 < lam0 ∧ ∃ N0 : ℝ≥0, ∀ lam : ℝ, lam0 ≤ lam → ∀ v : E × ℝ → ℝ,
      IsC21On univ v → HasCompactSupport v → (∀ X ∈ tsupport v, X.1 ∈ K) →
      eLpNorm (kL (fun X => -cT v X)) q (volume.restrict (parabolicCyl Ω ⊥)) +
          eLpNorm (Krylov.hessNorm (fun i j => kL (cXX v i j))) q
            (volume.restrict (parabolicCyl Ω ⊥)) +
          ENNReal.ofReal (Real.sqrt lam) *
            eLpNorm (gradNorm (fun i => kL (cX v i))) q (volume.restrict (parabolicCyl Ω ⊥)) +
          ENNReal.ofReal lam * eLpNorm (kL v) q (volume.restrict (parabolicCyl Ω ⊥)) ≤
        (N0 : ℝ≥0∞) * eLpNorm (kL (fun X => kOp a b c v X - lam * v X)) q
          (volume.restrict (parabolicCyl Ω ⊥)) := by
  rcases K.eq_empty_or_nonempty with hKe | hKne
  · -- `K = ∅`: every admissible `v` vanishes
    refine ⟨1, one_pos, 0, fun lam _ v _ _ hs => ?_⟩
    have hv : ∀ X, X ∉ tsupport v := fun X hX => by simpa [hKe] using hs X hX
    have h0 : ∀ g : E × ℝ → ℝ, (∀ X, g X = 0) → kL g = 0 := fun g hg => by
      funext z; simp [kL, hg]
    rw [h0 _ fun X => by simp [cT_eq_zero_of_notMem (hv X)], h0 _ fun X => by
      simp [image_eq_zero_of_notMem_tsupport (hv X)]]
    have hX0 : ∀ i, kL (cX v i) = 0 := fun i => h0 _ fun X => cX_eq_zero_of_notMem (hv X) i
    have hXX0 : ∀ i j, kL (cXX v i j) = 0 := fun i j =>
      h0 _ fun X => cXX_eq_zero_of_notMem (hv X) i j
    have hg : gradNorm (fun i => kL (cX v i)) = 0 := by
      funext z; simp [gradNorm, hX0]
    have hh : Krylov.hessNorm (fun i j => kL (cXX v i j)) = 0 := by
      funext z; simp [Krylov.hessNorm, hXX0]
    rw [hg, hh]
    simp
  -- the data of the sealed estimate
  have hΩo : IsOpen Ω := setting_isOpen hset
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩb : Bornology.IsBounded Ω := setting_isBounded hset
  have hcpt : IsCompact (closure Ω) := setting_isCompact_closure hset
  obtain ⟨κ, hκ, hell⟩ := setting_exists_symmPart_elliptic hset
  obtain ⟨Kc, hKc0, hKc⟩ := setting_exists_coeff_bound hset
  obtain ⟨P, hP, hpP⟩ := hp_C1
  obtain ⟨LP, hLP⟩ := hP.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    hcpt
  obtain ⟨MP, hMP⟩ := hcpt.exists_bound_of_continuousOn hP.continuous.continuousOn
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_thickening_subset_open hΩo hKΩ
  have hpc : ContinuousOn p (frontier Ω) :=
    hP.continuous.continuousOn.congr fun x hx => hpP hx
  obtain ⟨δo, hδo, hobl⟩ := setting_exists_oblique_lower hset hN hpc
  set K' : ℝ := Kc + |MP| with hK'
  have hK'0 : 0 ≤ K' := by positivity
  set β : Fin N → ℝ × (Fin N → ℝ) → ℝ := fun i z =>
    chiCut K δ (WithLp.toLp 2 z.2) * P (WithLp.toLp 2 z.2) i with hβ
  have hmapsc : ∀ z ∈ closure (parabolicCyl Ω ⊥), WithLp.toLp 2 z.2 ∈ closure Ω := fun z hz =>
    map_mem_closure (f := fun z : ℝ × (Fin N → ℝ) => WithLp.toLp 2 z.2)
      EllipticOblique.Internal.continuous_toLp_snd' hz fun w hw => hw.2
  have hqmp := EllipticOblique.Internal.quasiMeasurePreserving_toLp_snd hΩm (⊥ : WithBot ℝ)
  have hPi : ∀ x ∈ closure Ω, ∀ i, |P x i| ≤ |MP| := fun x hx i =>
    ((PiLp.norm_apply_le (P x) i).trans (hMP x hx)).trans (le_abs_self _)
  obtain ⟨lam0, hlam0, N0, hEst⟩ := parabolic_obliqueRobin_W12p N hN hq hq'
    (setting_isC11Domain hset hN) hκ hK'0 hδo (θ := 1) (by norm_num)
    (fun z => symmPart a (WithLp.toLp 2 z.2)) (fun i z => b (WithLp.toLp 2 z.2) i)
    (fun z => c (WithLp.toLp 2 z.2)) β (fun _ => 0)
    (fun z _ i j => symmPart_symm _ i j) (fun z hz ξ => hell _ hz.2 ξ)
    (EllipticOblique.Internal.uniformContinuousOn_lift_of_continuousOn hΩb
      (continuousOn_symmPart hset.2.1))
    (fun i => (((EuclideanSpace.proj i).continuous.comp_continuousOn
      (hset.2.2.1.mono subset_closure)).aemeasurable hΩm).comp_quasiMeasurePreserving hqmp)
    (fun i z hz => ((PiLp.norm_apply_le _ i).trans (hKc _ (subset_closure hz.2)).2.1).trans
      (by rw [hK']; linarith [abs_nonneg MP]))
    (((hset.2.2.2.1.mono subset_closure).aemeasurable hΩm).comp_quasiMeasurePreserving hqmp)
    (fun z hz => (hKc _ (subset_closure hz.2)).2.2.trans (by rw [hK']; linarith [abs_nonneg MP]))
    (fun i => ⟨⟨LP + |MP| / δ, by positivity⟩, fun t x hx y hy => by
      simp only [hβ, WithLp.toLp_ofLp]
      have h1 := lipschitz_apply_of_lipschitzOnWith hLP i x hx y hy
      have h2 := abs_chiCut_sub_le K hδ x y
      have h3 := chiCut_nonneg K hδ x
      have h4 := chiCut_le_one K δ x
      have e : chiCut K δ x * P x i - chiCut K δ y * P y i =
          chiCut K δ x * (P x i - P y i) + (chiCut K δ x - chiCut K δ y) * P y i := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg h3]
      have h5 := hPi y hy i
      have hd : 0 ≤ dist x y := dist_nonneg
      calc chiCut K δ x * |P x i - P y i| + |chiCut K δ x - chiCut K δ y| * |P y i|
          ≤ 1 * (LP * dist x y) + dist x y / δ * |MP| :=
            add_le_add (mul_le_mul h4 h1 (abs_nonneg _) zero_le_one)
              (mul_le_mul h2 h5 (abs_nonneg _) (by positivity))
        _ = (LP + |MP| / δ) * dist x y := by ring⟩)
    (fun i => ⟨0, fun t s x hx => by simp [hβ]⟩)
    (fun i z hz => by
      simp only [hβ]
      rw [abs_mul, abs_of_nonneg (chiCut_nonneg K hδ _)]
      calc chiCut K δ (WithLp.toLp 2 z.2) * |P (WithLp.toLp 2 z.2) i| ≤ 1 * |MP| :=
            mul_le_mul (chiCut_le_one K δ _) (hPi _ (hmapsc z hz) i) (abs_nonneg _)
              zero_le_one
        _ ≤ K' := by rw [hK']; linarith)
    ⟨0, fun t x hx y hy => by simp⟩ ⟨0, fun t s x hx => by simp⟩
    (fun z hz => by simpa using hK'0)
    (fun t x hx => by
      have h1 : ∀ i, β i (t, WithLp.ofLp x) = p x i := fun i => by
        have hxΩ : x ∉ Ω := by
          have hx' := hx
          rw [hΩo.frontier_eq] at hx'
          exact hx'.2
        have hxK : x ∉ thickening δ K := fun h => hxΩ (hthick h)
        simp only [hβ, WithLp.toLp_ofLp, chiCut_eq_one hKne hδ hxK, one_mul, hpP hx]
      simpa only [h1] using hobl x hx)
  refine ⟨lam0, hlam0, N0, fun lam hlam v hv hc hs => ?_⟩
  -- the boundary term vanishes identically
  have hB : IsW01pZero q (parabolicCyl Ω ⊥) (fun z => ∑ i, (β i z : ℂ) * kL (cX v i) z +
      (((fun _ => (0 : ℝ)) z : ℝ) : ℂ) * kL v z - (0 : ℝ × (Fin N → ℝ) → ℂ) z) := by
    convert ReactionDiffusionLib.ParabolicOblique.IVP.isW01pZero_zero' q (parabolicCyl Ω ⊥)
      using 1
    funext z
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Pi.zero_apply, sub_zero]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hz : ((WithLp.toLp 2 z.2, -z.1) : E × ℝ) ∈ tsupport v
    · simp [hβ, chiCut_eq_zero δ (hs _ hz)]
    · simp [kL, cX_eq_zero_of_notMem hz]
  have est := (hEst ⊥ lam hlam).2 (kL v) (kL (fun X => -cT v X)) (fun i => kL (cX v i))
    (fun i j => kL (cXX v i j)) (isW12pSobolev_kL hv hc q _) 0 0 (fun _ => 0)
    (ReactionDiffusionLib.ParabolicOblique.IVP.isLiftClassG_zero' q _) hB
  have hg0 : gradNorm (fun _ : Fin N => (0 : ℝ × (Fin N → ℝ) → ℂ)) = 0 := by
    funext z; simp [gradNorm]
  simp only [hg0, eLpNorm_zero, mul_zero, add_zero] at est
  have hop : (fun z => kL (fun X => -cT v X) z +
      ∑ i, ∑ j, (symmPart a (WithLp.toLp 2 z.2) i j : ℂ) * kL (cXX v i j) z +
      ∑ i, (b (WithLp.toLp 2 z.2) i : ℂ) * kL (cX v i) z +
      (c (WithLp.toLp 2 z.2) : ℂ) * kL v z - (lam : ℂ) * kL v z) =
      kL (fun X => kOp a b c v X - lam * v X) := funext fun z => kOp_kL a b c v lam z
  rw [hop] at est
  exact est

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
