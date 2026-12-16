/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Balls
public import ReactionDiffusionLib.Krylov.Internal.Ch03.HardyLittlewood

/-!
# Krylov, Theorem 3.3.2 and Corollary 3.3.3: elliptic parts (balls in `ℝ^d`)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§3, pp. 88–91. Krylov proves the parabolic inequality and says that the elliptic one "is proved
similarly"; the proof here is the one of `HardyLittlewood.lean` with balls in place of cylinders:

* `isOpen_setOf_lt_iSup_ball`: `{𝕄f > λ}` and `{f^♯ > λ}` are open, hence `𝕄f`, `f^♯` are
  measurable.
* `mul_volume_lt_ballMaximal_le`: the weak-type estimate `λ|{𝕄f > λ}| ≤ 5^d ∫|f|`, by the
  covering argument on compact subsets of `{𝕄f > λ}` with Mathlib's Vitali lemma
  (`Vitali.exists_disjoint_subfamily_covering_enlargement`), enlargement factor `2` in the radius.
* The strong-type bound by TauCeti's Marcinkiewicz interpolation
  (`TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup`).
* `thm_3_3_2_elliptic`, `cor_3_3_3_elliptic`, and the statements with both parts,
  `thm_3_3_2_full`, `cor_3_3_3_full`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

theorem euclBall_subset_of_inter {ra rb : ℝ} {ca cb : Fin d → ℝ} (hrab : ra ≤ 2 * rb)
    (hne : (euclBallL2 ca ra ∩ euclBallL2 cb rb).Nonempty) :
    euclBallL2 ca ra ⊆ euclBallL2 cb (5 * rb) := by
  obtain ⟨w, hwa, hwb⟩ := hne
  intro x hx
  rw [mem_euclBall_iff_dist] at hwa hwb hx ⊢
  calc dist (WithLp.toLp 2 x) (WithLp.toLp 2 cb)
      ≤ dist (WithLp.toLp 2 x) (WithLp.toLp 2 ca) +
          dist (WithLp.toLp 2 ca) (WithLp.toLp 2 w) +
          dist (WithLp.toLp 2 w) (WithLp.toLp 2 cb) := dist_triangle4 _ _ _ _
    _ < ra + ra + rb := by
        rw [dist_comm (WithLp.toLp 2 ca)]
        gcongr
    _ ≤ 5 * rb := by linarith

theorem volume_euclBall_five_mul (c : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclBallL2 c (5 * r)) = ENNReal.ofReal (5 ^ d) * volume (euclBallL2 c r) := by
  rw [volume_euclBall _ (by positivity), volume_euclBall _ hr, mul_pow,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- The superlevel sets of a supremum over the balls containing a point are open. -/
theorem isOpen_setOf_lt_iSup_ball (φ : ℝ → (Fin d → ℝ) → ℝ≥0∞) (s : ℝ≥0∞) :
    IsOpen {x | s < ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBallL2 c r), φ r c} := by
  refine isOpen_iff_forall_mem_open.2 fun x hx => ?_
  simp only [mem_ofPred_eq, lt_iSup_iff] at hx
  obtain ⟨r, hr, c, hxc, hlt⟩ := hx
  refine ⟨euclBallL2 c r, fun w hw => ?_, isOpen_euclBall c r, hxc⟩
  exact hlt.trans_le (le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c
    (_ : w ∈ euclBallL2 c r) => φ r c) c hw le_rfl))

theorem measurable_iSup_ball (φ : ℝ → (Fin d → ℝ) → ℝ≥0∞) :
    Measurable fun x => ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBallL2 c r), φ r c :=
  (lowerSemicontinuous_iff_isOpen_preimage.2 fun s => isOpen_setOf_lt_iSup_ball φ s).measurable

theorem measurable_ballMaximal (f : (Fin d → ℝ) → ℝ) : Measurable (ballMaximalR f) :=
  measurable_iSup_ball _

theorem measurable_ballSharp (f : (Fin d → ℝ) → ℝ) : Measurable (ballSharpR f) :=
  measurable_iSup_ball _

/-- The weak-type `(1,1)` estimate for the elliptic `𝕄` (Krylov, p. 89, (3), for balls). -/
theorem mul_volume_lt_ballMaximal_le (f : (Fin d → ℝ) → ℝ) (s : ℝ≥0∞) :
    s * volume {x | s < ballMaximalR f x} ≤ ENNReal.ofReal (5 ^ d) * ∫⁻ x, ‖f x‖ₑ := by
  set A := {x | s < ballMaximalR f x}
  have hA : IsOpen A := isOpen_setOf_lt_iSup_ball _ s
  rw [hA.measure_eq_iSup_isCompact volume, ENNReal.mul_iSup]
  refine iSup_le fun K => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hKA => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hK => ?_
  have hex : ∀ x : K, ∃ rc : ℝ × (Fin d → ℝ), 0 < rc.1 ∧
      (x : Fin d → ℝ) ∈ euclBallL2 rc.2 rc.1 ∧
      s * volume (euclBallL2 rc.2 rc.1) < ∫⁻ w in euclBallL2 rc.2 rc.1, ‖f w‖ₑ := by
    intro x
    have hx := hKA x.2
    simp only [A, mem_ofPred_eq, ballMaximalR, lt_iSup_iff] at hx
    obtain ⟨r, hr, c, hxc, hlt⟩ := hx
    refine ⟨(r, c), hr, hxc, ?_⟩
    rwa [setLAverage_eq, ENNReal.lt_div_iff_mul_lt (Or.inl (volume_euclBall_ne_zero c hr))
      (Or.inl (volume_euclBall_ne_top c hr))] at hlt
  choose rc hrpos hxmem hlt using hex
  set B : K → Set (Fin d → ℝ) := fun x => euclBallL2 (rc x).2 (rc x).1
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover B (fun x => isOpen_euclBall _ _)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxmem ⟨x, hx⟩⟩
  obtain ⟨u, hut, hud, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement B
    (T : Set K) (fun x => (rc x).1) 2 one_lt_two (fun a _ => (hrpos a).le)
    (∑ a ∈ T, (rc a).1) (fun a ha => Finset.single_le_sum (fun b _ => (hrpos b).le) ha)
    fun a _ => ⟨a, hxmem a⟩
  have hu : u.Countable := (T.finite_toSet.subset hut).countable
  have hKsub : K ⊆ ⋃ b ∈ u, euclBallL2 (rc b).2 (5 * (rc b).1) := by
    intro x hx
    obtain ⟨a, haT, hxa⟩ := mem_iUnion₂.1 (hT hx)
    obtain ⟨b, hbu, hne, hle⟩ := hcov a haT
    exact mem_iUnion₂.2 ⟨b, hbu, euclBall_subset_of_inter hle hne hxa⟩
  calc s * volume K ≤ s * ∑' b : u, volume (euclBallL2 (rc b).2 (5 * (rc b).1)) :=
        mul_le_mul' le_rfl ((measure_mono hKsub).trans (measure_biUnion_le _ hu _))
    _ = ENNReal.ofReal (5 ^ d) * ∑' b : u, s * volume (B b) := by
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun b => ?_
        rw [volume_euclBall_five_mul _ (hrpos b)]
        ring
    _ ≤ ENNReal.ofReal (5 ^ d) * ∑' b : u, ∫⁻ w in B b, ‖f w‖ₑ :=
        mul_le_mul' le_rfl (tsum_le_tsum fun b => (hlt b).le)
    _ = ENNReal.ofReal (5 ^ d) * ∫⁻ w in ⋃ b ∈ u, B b, ‖f w‖ₑ := by
        rw [lintegral_biUnion hu (fun b _ => measurableSet_euclBall _ _) hud]
    _ ≤ _ := mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)

theorem ballMaximal_add_le {f g : (Fin d → ℝ) → ℝ} (hf : AEMeasurable f volume)
    (x : Fin d → ℝ) : ballMaximalR (f + g) x ≤ ballMaximalR f x + ballMaximalR g x := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hx => ?_
  calc ⨍⁻ w in euclBallL2 c r, ‖(f + g) w‖ₑ
      ≤ ⨍⁻ w in euclBallL2 c r, (‖f w‖ₑ + ‖g w‖ₑ) := by
        simp only [setLAverage_eq]
        gcongr with w
        exact eNorm_add_le _ _
    _ = (⨍⁻ w in euclBallL2 c r, ‖f w‖ₑ) + ⨍⁻ w in euclBallL2 c r, ‖g w‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_left' hf.eNorm.restrict, ENNReal.add_div]
    _ ≤ _ := add_le_add (setLAverage_le_ballMaximal f hr hx) (setLAverage_le_ballMaximal g hr hx)

theorem ballMaximal_le_eLpNormEssSup (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ballMaximalR f x ≤ eLpNormEssSup f volume := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun _ => ?_
  rw [setLAverage_eq]
  refine ENNReal.div_le_of_le_mul ?_
  calc ∫⁻ w in euclBallL2 c r, ‖f w‖ₑ
      ≤ ∫⁻ _ in euclBallL2 c r, eLpNormEssSup f volume :=
        lintegral_mono_ae (ae_restrict_of_ae ae_le_eLpNormEssSup)
    _ = _ := setLIntegral_const _ _

/-- **Krylov, Theorem 3.3.2 (Hardy–Littlewood) (p. 88)**, elliptic part. "Let `p ∈ (1,∞)` and
[...] `f ∈ 𝓛_p`. Then [...] `𝕄f ∈ 𝓛_p`, and [...] `‖𝕄f‖_{𝓛_p} ≤ N‖f‖_{𝓛_p}`, where the
constants `N` are independent of [...] `f`." Here `𝓛_p = 𝓛_p(ℝ^d)`. -/
theorem thm_3_3_2_elliptic (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume →
      MemLp (ballMaximalR f) p volume ∧
        eLpNorm (ballMaximalR f) p volume ≤ N * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set P := p.toReal
  have hP : 1 < P := one_lt_toReal hp hp'
  have hP0 : 0 < P := by linarith
  set K : ℝ≥0∞ := ENNReal.ofReal (P * (1 / 2) ^ (1 - P) / (P - 1)) *
    (ENNReal.ofReal (1 / 2)⁻¹ * ENNReal.ofReal (5 ^ d))
  have hK : K ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hK' : K ^ (1 / P) ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hK
  refine ⟨(K ^ (1 / P)).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal hK']
  have hint := TauCeti.lintegral_rpow_le_of_mul_meas_lt_le_of_le_eLpNormEssSup
    (T := fun u : (Fin d → ℝ) → ℝ => ballMaximalR u) (A := ENNReal.ofReal (5 ^ d))
    (b := 1) (c := 1 / 2) (d := 1 / 2) hf.aestronglyMeasurable.aemeasurable
    (measurable_ballMaximal f).aemeasurable hP zero_le_one (by norm_num) (by norm_num)
    (by norm_num) (fun f g hf _ => Eventually.of_forall fun x => ballMaximal_add_le hf x)
    (fun f _ s => mul_volume_lt_ballMaximal_le f s)
    (fun f _ => Eventually.of_forall fun x => by
      simpa using ballMaximal_le_eLpNormEssSup f x)
  have hbound : eLpNorm (ballMaximalR f) p volume ≤ K ^ (1 / P) * eLpNorm f p volume := by
    rw [eLpNorm_eq_lintegral_rpow_of_measurable (measurable_ballMaximal f).aemeasurable hp0 hp',
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp' hf.aestronglyMeasurable,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    exact ENNReal.rpow_le_rpow hint (by positivity)
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top hK'.lt_top hf.eLpNorm_lt_top), hbound⟩

/-- `f^♯ ≤ 2𝕄f` (Krylov, p. 91). -/
theorem ballSharp_le_two_mul_ballMaximal (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    ballSharpR f x ≤ 2 * ballMaximalR f x := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hx => ?_
  set B := euclBallL2 c r
  have hB0 := volume_euclBall_ne_zero c hr
  have hBtop := volume_euclBall_ne_top c hr
  calc ⨍⁻ w in B, ‖f w - ⨍ v in B, f v‖ₑ
      ≤ ⨍⁻ w in B, (‖f w‖ₑ + ‖⨍ v in B, f v‖ₑ) := by
        simp only [setLAverage_eq]
        gcongr with w
        exact eNorm_sub_le
    _ = (⨍⁻ w in B, ‖f w‖ₑ) + ‖⨍ v in B, f v‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
          ENNReal.mul_div_cancel_right hB0 hBtop]
    _ ≤ (⨍⁻ w in B, ‖f w‖ₑ) + ⨍⁻ w in B, ‖f w‖ₑ := by
        gcongr
        exact enorm_setAverage_le' volume B f
    _ ≤ 2 * ballMaximalR f x := by
        rw [← two_mul]
        gcongr
        exact setLAverage_le_ballMaximal f hr hx

/-- On `ℝ^0` (a point) every `f^♯` vanishes. -/
theorem ballSharp_of_eq_zero (hd : d = 0) (f : (Fin d → ℝ) → ℝ) : ballSharpR f = 0 := by
  subst hd
  funext x
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun _ => ?_)
    zero_le
  have hcst : ∀ y, f y - ⨍ v in euclBallL2 c r, f v = 0 := fun y => by
    rw [show (fun v => f v) = fun _ => f y from funext fun v => congrArg f (Subsingleton.elim v y),
      setAverage_const (volume_euclBall_ne_zero c hr) (volume_euclBall_ne_top c hr), sub_self]
  simp [hcst]

/-- **Krylov, Corollary 3.3.3 (p. 90)**, elliptic part. "For `p ∈ (1,∞)` there is a constant
`N = N(d,p)` such that, for any [...] `f ∈ 𝓛_p`, we have [...] `‖f^♯‖_{𝓛_p} ≤ N‖f^#‖_{𝓛_p}`."

`𝓛_p = 𝓛_p(ℝ^d)`; `f^#` is the dyadic sharp function of the dyadic cubes of `ℝ^d`
(Example 3.1.2). -/
theorem cor_3_3_3_elliptic (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume →
      eLpNorm (ballSharpR f) p volume ≤
        N * eLpNorm (dyadicSharpR volume (dyadicPartition d) f) p volume := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact ⟨0, fun f _ => by simp [ballSharp_of_eq_zero hd f]⟩
  obtain ⟨N₁, hN₁⟩ := thm_3_3_2_elliptic d hp hp'
  have hF := isFiltrationOfPartitions_dyadic hd
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ d : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  have hN₂ : N₂ ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(2 * N₁ * N₂).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top) hN₂)]
  calc eLpNorm (ballSharpR f) p volume
      ≤ eLpNorm (fun x => 2 * ballMaximalR f x) p volume :=
        eLpNorm_mono_eNorm (measurable_ballSharp f).aestronglyMeasurable fun x => by
          simpa using ballSharp_le_two_mul_ballMaximal f x
    _ = 2 * eLpNorm (ballMaximalR f) p volume :=
        eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)
    _ ≤ 2 * (N₁ * eLpNorm f p volume) := by gcongr; exact (hN₁ f hf).2
    _ ≤ 2 * (N₁ * (N₂ * eLpNorm (dyadicSharpR volume (dyadicPartition d) f) p volume)) := by
        gcongr
        exact hF.thm_3_2_10 hp hp' hf
    _ = _ := by ring

/-- **Krylov, Theorem 3.3.2 (p. 88)**, both parts. "Let `p ∈ (1,∞)` and `g ∈ 𝓛_p(ℝ^{d+1})`
and `f ∈ 𝓛_p`. Then `𝕄g ∈ 𝓛_p(ℝ^{d+1})`, `𝕄f ∈ 𝓛_p`, and
`‖𝕄g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g‖_{𝓛_p(ℝ^{d+1})}`, `‖𝕄f‖_{𝓛_p} ≤ N‖f‖_{𝓛_p}`, (2) where the constants
`N` are independent of `g` and `f`." -/
theorem thm_3_3_2_full (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℝ, MemLp g p volume →
        MemLp (cylMaximalR g) p volume ∧
          eLpNorm (cylMaximalR g) p volume ≤ N * eLpNorm g p volume) ∧
      ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume →
        MemLp (ballMaximalR f) p volume ∧
          eLpNorm (ballMaximalR f) p volume ≤ N * eLpNorm f p volume := by
  obtain ⟨N₁, h₁⟩ := thm_3_3_2 d hp hp'
  obtain ⟨N₂, h₂⟩ := thm_3_3_2_elliptic d hp hp'
  refine ⟨max N₁ N₂, fun g hg => ⟨(h₁ g hg).1, (h₁ g hg).2.trans ?_⟩,
    fun f hf => ⟨(h₂ f hf).1, (h₂ f hf).2.trans ?_⟩⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

/-- **Krylov, Corollary 3.3.3 (p. 90)**, both parts. "For `p ∈ (1,∞)` there is a constant
`N = N(d,p)` such that, for any `g ∈ 𝓛_p(ℝ^{d+1})` and `f ∈ 𝓛_p`, we have
`‖g^♯‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^#‖_{𝓛_p(ℝ^{d+1})}`, `‖f^♯‖_{𝓛_p} ≤ N‖f^#‖_{𝓛_p}`."

`g^#` is relative to the parabolic dyadic cubes (Example 3.1.3), `f^#` to the dyadic cubes of
`ℝ^d` (Example 3.1.2). -/
theorem cor_3_3_3_full (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℝ, MemLp g p volume →
        eLpNorm (cylSharpR g) p volume ≤
          N * eLpNorm (dyadicSharpR volume (parabolicDyadicPartition d) g) p volume) ∧
      ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume →
        eLpNorm (ballSharpR f) p volume ≤
          N * eLpNorm (dyadicSharpR volume (dyadicPartition d) f) p volume := by
  obtain ⟨N₁, h₁⟩ := cor_3_3_3 d hp hp'
  obtain ⟨N₂, h₂⟩ := cor_3_3_3_elliptic d hp hp'
  refine ⟨max N₁ N₂, fun g hg => (h₁ g hg).trans ?_, fun f hf => (h₂ f hf).trans ?_⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

end ReactionDiffusionLib.Krylov

end
