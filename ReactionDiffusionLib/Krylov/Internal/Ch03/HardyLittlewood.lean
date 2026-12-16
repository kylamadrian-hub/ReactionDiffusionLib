/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Cylinders
public import Mathlib.MeasureTheory.Covering.Vitali
public import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic

/-!
# Krylov, Theorem 3.3.2 (Hardy–Littlewood for parabolic cylinders) and Corollary 3.3.3

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§3, pp. 88–91.

* `isOpen_setOf_lt_iSup_cyl`: `{𝕄g > λ}` and `{g^♯ > λ}` are open (p. 89), hence `𝕄g`, `g^♯`
  are measurable.
* `mul_volume_lt_cylMaximal_le`: the weak-type estimate `λ|{𝕄g > λ}| ≤ N ∫|g|`, by Krylov's
  covering argument on compact subsets of `{𝕄g > λ}` (p. 89–90), with Mathlib's Vitali lemma
  (`Vitali.exists_disjoint_subfamily_covering_enlargement`) and enlargement factor `2` in the
  radius (Krylov uses the threefold dilation and the largest volume; the constant differs).
* `thm_3_3_2`, `cor_3_3_3` (parabolic parts). The strong-type bound is obtained from the weak
  type `(1,1)` and the `L_∞` bound by TauCeti's Marcinkiewicz interpolation
  (`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`) instead of Krylov's
  repetition of the proof of Theorem 3.2.4; the constant `N` is not explicit in Krylov either.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- The enlargement `Q*` of `Q_r(c)`: `(c₀ − 4r², c₀ + 5r²) × B_{5r}(c')`. -/
def cylEnlarge (r : ℝ) (c : ℝ × (Fin d → ℝ)) : Set (ℝ × (Fin d → ℝ)) :=
  Ioo (c.1 - 4 * r ^ 2) (c.1 + 5 * r ^ 2) ×ˢ euclBallL2 c.2 (5 * r)

theorem mem_euclBall_iff_dist {x y : Fin d → ℝ} {r : ℝ} :
    y ∈ euclBallL2 x r ↔ dist (WithLp.toLp 2 y) (WithLp.toLp 2 x) < r := by
  rw [euclBall_eq_preimage]
  rfl

theorem parabolicCylinder_subset_cylEnlarge {ra rb : ℝ} {ca cb : ℝ × (Fin d → ℝ)}
    (hra : 0 < ra) (hrab : ra ≤ 2 * rb)
    (hne : (parabolicCylinderL2 ra ca ∩ parabolicCylinderL2 rb cb).Nonempty) :
    parabolicCylinderL2 ra ca ⊆ cylEnlarge rb cb := by
  obtain ⟨w, ⟨⟨hw1a, hw2a⟩, hwxa⟩, ⟨⟨hw1b, hw2b⟩, hwxb⟩⟩ := hne
  rintro x ⟨⟨hx1, hx2⟩, hxx⟩
  have hra2 : ra ^ 2 ≤ 4 * rb ^ 2 := by nlinarith
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  rw [mem_euclBall_iff_dist] at hwxa hwxb hxx ⊢
  calc dist (WithLp.toLp 2 x.2) (WithLp.toLp 2 cb.2)
      ≤ dist (WithLp.toLp 2 x.2) (WithLp.toLp 2 ca.2) +
          dist (WithLp.toLp 2 ca.2) (WithLp.toLp 2 w.2) +
          dist (WithLp.toLp 2 w.2) (WithLp.toLp 2 cb.2) := dist_triangle4 _ _ _ _
    _ < ra + ra + rb := by
        rw [dist_comm (WithLp.toLp 2 ca.2)]
        gcongr
    _ ≤ 5 * rb := by linarith

theorem volume_cylEnlarge (c : ℝ × (Fin d → ℝ)) {r : ℝ} (hr : 0 < r) :
    volume (cylEnlarge r c) = ENNReal.ofReal (9 * 5 ^ d) * volume (parabolicCylinderL2 r c) := by
  rw [volume_parabolicCylinder _ hr, cylEnlarge, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Ioo, volume_euclBall _ (by positivity),
    show c.1 + 5 * r ^ 2 - (c.1 - 4 * r ^ 2) = 9 * r ^ 2 by ring, ← mul_assoc, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 2
  ring

/-- The superlevel sets of a supremum over the cylinders containing a point are open. -/
theorem isOpen_setOf_lt_iSup_cyl (φ : ℝ → ℝ × (Fin d → ℝ) → ℝ≥0∞) (s : ℝ≥0∞) :
    IsOpen {z | s < ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ))
      (_ : z ∈ parabolicCylinderL2 r c), φ r c} := by
  refine isOpen_iff_forall_mem_open.2 fun z hz => ?_
  simp only [mem_ofPred_eq, lt_iSup_iff] at hz
  obtain ⟨r, hr, c, hzc, hlt⟩ := hz
  refine ⟨parabolicCylinderL2 r c, fun w hw => ?_, isOpen_parabolicCylinder r c, hzc⟩
  exact hlt.trans_le (le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c
    (_ : w ∈ parabolicCylinderL2 r c) => φ r c) c hw le_rfl))

theorem measurable_iSup_cyl (φ : ℝ → ℝ × (Fin d → ℝ) → ℝ≥0∞) :
    Measurable fun z => ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ))
      (_ : z ∈ parabolicCylinderL2 r c), φ r c :=
  (lowerSemicontinuous_iff_isOpen_preimage.2 fun s => isOpen_setOf_lt_iSup_cyl φ s).measurable

theorem measurable_cylMaximal (g : ℝ × (Fin d → ℝ) → ℝ) : Measurable (cylMaximalR g) :=
  measurable_iSup_cyl _

theorem measurable_cylSharp (g : ℝ × (Fin d → ℝ) → ℝ) : Measurable (cylSharpR g) :=
  measurable_iSup_cyl _

/-- The weak-type `(1,1)` estimate for `𝕄` (Krylov, p. 89, (3)). -/
theorem mul_volume_lt_cylMaximal_le (g : ℝ × (Fin d → ℝ) → ℝ) (s : ℝ≥0∞) :
    s * volume {z | s < cylMaximalR g z} ≤ ENNReal.ofReal (9 * 5 ^ d) * ∫⁻ z, ‖g z‖ₑ := by
  set A := {z | s < cylMaximalR g z}
  have hA : IsOpen A := isOpen_setOf_lt_iSup_cyl _ s
  rw [hA.measure_eq_iSup_isCompact volume, ENNReal.mul_iSup]
  refine iSup_le fun K => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hKA => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hK => ?_
  have hex : ∀ z : K, ∃ rc : ℝ × (ℝ × (Fin d → ℝ)), 0 < rc.1 ∧
      (z : ℝ × (Fin d → ℝ)) ∈ parabolicCylinderL2 rc.1 rc.2 ∧
      s * volume (parabolicCylinderL2 rc.1 rc.2) <
        ∫⁻ w in parabolicCylinderL2 rc.1 rc.2, ‖g w‖ₑ := by
    intro z
    have hz := hKA z.2
    simp only [A, mem_ofPred_eq, cylMaximalR, lt_iSup_iff] at hz
    obtain ⟨r, hr, c, hzc, hlt⟩ := hz
    refine ⟨(r, c), hr, hzc, ?_⟩
    rwa [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (volume_parabolicCylinder_ne_zero c hr))
      (Or.inl (volume_parabolicCylinder_ne_top c hr))] at hlt
  choose rc hrpos hzmem hlt using hex
  set B : K → Set (ℝ × (Fin d → ℝ)) := fun z => parabolicCylinderL2 (rc z).1 (rc z).2
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover B (fun z => isOpen_parabolicCylinder _ _)
    fun z hz => mem_iUnion.2 ⟨⟨z, hz⟩, hzmem ⟨z, hz⟩⟩
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B
    (T : Set K) (fun z => (rc z).1) 2 one_lt_two (fun a _ => (hrpos a).le)
    (∑ a ∈ T, (rc a).1) (fun a ha => Finset.single_le_sum (fun b _ => (hrpos b).le) ha)
    fun a _ => ⟨a, hzmem a⟩
  have hu : u.Countable := (T.finite_toSet.subset hut).countable
  have hKsub : K ⊆ ⋃ b ∈ u, cylEnlarge (rc b).1 (rc b).2 := by
    intro z hz
    obtain ⟨a, haT, hza⟩ := mem_iUnion₂.1 (hT hz)
    obtain ⟨b, hbu, hne, hle⟩ := hcov a haT
    exact mem_iUnion₂.2 ⟨b, hbu, parabolicCylinder_subset_cylEnlarge (hrpos a) hle hne hza⟩
  calc s * volume K ≤ s * ∑' b : u, volume (cylEnlarge (rc b).1 (rc b).2) :=
        mul_le_mul' le_rfl ((measure_mono hKsub).trans (measure_biUnion_le _ hu _))
    _ = ENNReal.ofReal (9 * 5 ^ d) * ∑' b : u, s * volume (B b) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [volume_cylEnlarge _ (hrpos b)]
        ring
    _ ≤ ENNReal.ofReal (9 * 5 ^ d) * ∑' b : u, ∫⁻ w in B b, ‖g w‖ₑ :=
        mul_le_mul' le_rfl (tsum_le_tsum fun b => (hlt b).le)
    _ = ENNReal.ofReal (9 * 5 ^ d) * ∫⁻ w in ⋃ b ∈ u, B b, ‖g w‖ₑ := by
        rw [lintegral_biUnion hu (fun b _ => measurableSet_parabolicCylinder _ _) hud]
    _ ≤ _ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

theorem cylMaximal_add_le {g h : ℝ × (Fin d → ℝ) → ℝ} (hg : AEMeasurable g volume)
    (z : ℝ × (Fin d → ℝ)) : cylMaximalR (g + h) z ≤ cylMaximalR g z + cylMaximalR h z := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hz => ?_
  calc ⨍⁻ w in parabolicCylinderL2 r c, ‖(g + h) w‖ₑ
      ≤ ⨍⁻ w in parabolicCylinderL2 r c, (‖g w‖ₑ + ‖h w‖ₑ) := by
        simp only [setLAverage_eq]
        gcongr with w
        exact eNorm_add_le _ _
    _ = (⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ) + ⨍⁻ w in parabolicCylinderL2 r c, ‖h w‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_left' hg.eNorm.restrict, ENNReal.add_div]
    _ ≤ _ := add_le_add (setLAverage_le_cylMaximal g hr hz) (setLAverage_le_cylMaximal h hr hz)

theorem cylMaximal_le_eLpNormEssSup (g : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) :
    cylMaximalR g z ≤ eLpNormEssSup g volume := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun _ => ?_
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ
      ≤ ∫⁻ _ in parabolicCylinderL2 r c, eLpNormEssSup g volume :=
        lintegral_mono_ae (ae_restrict_of_ae ae_le_eLpNormEssSup)
    _ = _ := setLIntegral_const _ _

/-- **Krylov, Theorem 3.3.2 (Hardy–Littlewood) (p. 88)**, parabolic part. "Let `p ∈ (1,∞)` and
`g ∈ 𝓛_p(ℝ^{d+1})` [...]. Then `𝕄g ∈ 𝓛_p(ℝ^{d+1})` [...], and
`‖𝕄g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g‖_{𝓛_p(ℝ^{d+1})}`, where the constants `N` are independent of `g`."

The elliptic half is `thm_3_3_2_elliptic` and both halves together are `thm_3_3_2_full`
(`EllipticHardyLittlewood.lean`). -/
theorem thm_3_3_2 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℝ, MemLp g p volume →
      MemLp (cylMaximalR g) p volume ∧
        eLpNorm (cylMaximalR g) p volume ≤ N * eLpNorm g p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set P := p.toReal
  have hP : 1 < P := one_lt_toReal hp hp'
  have hP0 : 0 < P := by linarith
  set K : ℝ≥0∞ := ENNReal.ofReal (P * (1 / 2) ^ (1 - P) / (P - 1)) *
    (ENNReal.ofReal (1 / 2)⁻¹ * ENNReal.ofReal (9 * 5 ^ d))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK' : K ^ (1 / P) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  refine ⟨(K ^ (1 / P)).toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal hK']
  have hint := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun u : ℝ × (Fin d → ℝ) → ℝ => cylMaximalR u) (A := ENNReal.ofReal (9 * 5 ^ d))
    (b := 1) (c := 1 / 2) (d := 1 / 2) hg.aestronglyMeasurable.aemeasurable
    (measurable_cylMaximal g).aemeasurable hP zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (fun g h hg _ => Eventually.of_forall fun z => cylMaximal_add_le hg z)
    (fun g _ s => mul_volume_lt_cylMaximal_le g s)
    (fun g _ => Eventually.of_forall fun z => by
      simpa using cylMaximal_le_eLpNormEssSup g z)
  have hbound : eLpNorm (cylMaximalR g) p volume ≤ K ^ (1 / P) * eLpNorm g p volume := by
    rw [eLpNorm_eq_lintegral_rpow_of_measurable (measurable_cylMaximal g).aemeasurable hp0 hp',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hg.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow hint (by positivity)
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top hK'.lt_top hg.eLpNorm_lt_top), hbound⟩

/-- `g^♯ ≤ 2𝕄g` (Krylov, p. 91). -/
theorem cylSharp_le_two_mul_cylMaximal (g : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) :
    cylSharpR g z ≤ 2 * cylMaximalR g z := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hz => ?_
  set Q := parabolicCylinderL2 r c
  have hQ0 := volume_parabolicCylinder_ne_zero c hr
  have hQtop := volume_parabolicCylinder_ne_top c hr
  calc ⨍⁻ w in Q, ‖g w - ⨍ v in Q, g v‖ₑ
      ≤ ⨍⁻ w in Q, (‖g w‖ₑ + ‖⨍ v in Q, g v‖ₑ) := by
        simp only [setLAverage_eq]
        gcongr with w
        exact eNorm_sub_le
    _ = (⨍⁻ w in Q, ‖g w‖ₑ) + ‖⨍ v in Q, g v‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
          ENNReal.mul_div_cancel_right hQ0 hQtop]
    _ ≤ (⨍⁻ w in Q, ‖g w‖ₑ) + ⨍⁻ w in Q, ‖g w‖ₑ := by
        gcongr
        exact enorm_setAverage_le' volume Q g
    _ ≤ 2 * cylMaximalR g z := by
        rw [← two_mul]
        gcongr
        exact setLAverage_le_cylMaximal g hr hz

/-- **Krylov, Corollary 3.3.3 (p. 90)**, parabolic part. "For `p ∈ (1,∞)` there is a constant
`N = N(d,p)` such that, for any `g ∈ 𝓛_p(ℝ^{d+1})` [...], we have
`‖g^♯‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^#‖_{𝓛_p(ℝ^{d+1})}`." The elliptic half is `cor_3_3_3_elliptic`
and both halves together are `cor_3_3_3_full` (`EllipticHardyLittlewood.lean`). -/
theorem cor_3_3_3 (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℝ, MemLp g p volume →
      eLpNorm (cylSharpR g) p volume ≤
        N * eLpNorm (dyadicSharpR volume (parabolicDyadicPartition d) g) p volume := by
  obtain ⟨N₁, hN₁⟩ := thm_3_3_2 d hp hp'
  have hF := isFiltrationOfPartitions_parabolicDyadic d
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ (d + 2) : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  have hN₂ : N₂ ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(2 * N₁ * N₂).toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top) hN₂)]
  calc eLpNorm (cylSharpR g) p volume
      ≤ eLpNorm (fun z => 2 * cylMaximalR g z) p volume :=
        eLpNorm_mono_eNorm (measurable_cylSharp g).aestronglyMeasurable fun z => by
          simpa using cylSharp_le_two_mul_cylMaximal g z
    _ = 2 * eLpNorm (cylMaximalR g) p volume :=
        eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)
    _ ≤ 2 * (N₁ * eLpNorm g p volume) := by gcongr; exact (hN₁ g hg).2
    _ ≤ 2 * (N₁ * (N₂ * eLpNorm (dyadicSharpR volume (parabolicDyadicPartition d) g) p
          volume)) := by
        gcongr
        exact hF.thm_3_2_10 hp hp' hg
    _ = _ := by ring

end ReactionDiffusionLib.Krylov

end
