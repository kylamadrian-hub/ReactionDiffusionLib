/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.Cylinders
public import ReactionDiffusionLib.Krylov.Internal.Ch03.Dyadic

/-!
# Krylov, §3.3: balls, the elliptic `𝕄f` and `f^♯`, and Theorem 3.3.1 (elliptic part)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§3, p. 87: "One obtains the corresponding "elliptic" counterparts of these functions by taking
`g` independent of `t` and one easily sees that `𝕄g(x) = sup_{B∈𝔹:x∈B} ⨍_B |g(y)| dy`,
`g^♯(x) = sup_{B∈𝔹:x∈B} ⨍_B |g(y) − g_B| dy`, where `𝔹` is the collection of balls in `ℝ^d`,
`g_B = ⨍_B g(y) dy = |B|⁻¹ ∫_B g(y) dy`, and `|B|` is the volume of `B`."

`ℝ^d = Fin d → ℝ`; the balls are the open Euclidean balls `B_r(c) = euclBallL2 c r`, `r > 0`
(as the cylinders `Q_r` of §3.3 are built on open balls). The elliptic dyadic sharp function
`f^#` is `dyadicSharpR volume (dyadicPartition d)` (Example 3.1.2).

* `ballMaximalR` (`𝕄f`), `ballSharpR` (`f^♯`).
* `dyadicSharp_le_ballSharp`: `f^# ≤ N f^♯` for `f ∈ 𝓛_{1,loc}(ℝ^d)` (the proof of Theorem 3.3.1
  with dyadic cubes and balls).
* `thm_3_3_1_elliptic`, `thm_3_3_1_full`: Krylov's Theorem 3.3.1, elliptic part and both parts.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ}

/-- **Krylov, §3.3 (p. 87).** `𝕄f(x) = sup_{B∈𝔹:x∈B} ⨍_B |f(y)| dy`, the supremum over the
balls `B = B_r(c)`, `r > 0`, containing `x`. -/
noncomputable def ballMaximalR (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBallL2 c r), ⨍⁻ y in euclBallL2 c r, ‖f y‖ₑ

/-- **Krylov, §3.3 (p. 87).** `f^♯(x) = sup_{B∈𝔹:x∈B} ⨍_B |f(y) − f_B| dy`. -/
noncomputable def ballSharpR (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBallL2 c r),
    ⨍⁻ y in euclBallL2 c r, ‖f y - ⨍ v in euclBallL2 c r, f v‖ₑ

theorem measurableSet_euclBall (x : Fin d → ℝ) (r : ℝ) : MeasurableSet (euclBallL2 x r) :=
  (isOpen_euclBall x r).measurableSet

theorem volume_euclBall_ne_top (x : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclBallL2 x r) ≠ ∞ := by
  rw [volume_euclBall x hr]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVolume_ne_top

theorem volume_euclBall_ne_zero (x : Fin d → ℝ) {r : ℝ} (hr : 0 < r) :
    volume (euclBallL2 x r) ≠ 0 := by
  rw [volume_euclBall x hr]
  exact mul_ne_zero (ENNReal.ofReal_pos.2 (by positivity)).ne' unitBallVolume_ne_zero

theorem setLAverage_le_ballMaximal (f : (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    {c x : Fin d → ℝ} (hx : x ∈ euclBallL2 c r) :
    ⨍⁻ y in euclBallL2 c r, ‖f y‖ₑ ≤ ballMaximalR f x :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : x ∈ euclBallL2 c r) =>
    ⨍⁻ y in euclBallL2 c r, ‖f y‖ₑ) c hx le_rfl)

theorem setLAverage_le_ballSharp (f : (Fin d → ℝ) → ℝ) {r : ℝ} (hr : 0 < r)
    {c x : Fin d → ℝ} (hx : x ∈ euclBallL2 c r) :
    ⨍⁻ y in euclBallL2 c r, ‖f y - ⨍ v in euclBallL2 c r, f v‖ₑ ≤ ballSharpR f x :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : x ∈ euclBallL2 c r) =>
    ⨍⁻ y in euclBallL2 c r, ‖f y - ⨍ v in euclBallL2 c r, f v‖ₑ) c hx le_rfl)

/-- The center of the ball enclosing the dyadic cube `C_n(i)`. -/
noncomputable def cubeBallCenter (n : ℤ) (i : Fin d → ℤ) : Fin d → ℝ :=
  fun k => ((i k : ℝ) + 1 / 2) * (2 : ℝ) ^ (-n)

/-- A dyadic cube of level `n` lies in a ball of radius `(d + 1)2^{−n}`. -/
theorem dyadicCube_subset_ball (n : ℤ) (i : Fin d → ℤ) :
    dyadicCube d n i ⊆ euclBallL2 (cubeBallCenter n i) (((d : ℝ) + 1) * (2 : ℝ) ^ (-n)) := by
  have hs : 0 < (2 : ℝ) ^ (-n) := zpow_pos (by norm_num) _
  have hd : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  intro y hy
  simp only [dyadicCube, mem_univ_pi, mem_Ico] at hy
  simp only [cubeBallCenter, euclBallL2, mem_ofPred_eq, EuclideanSpace.norm_eq, WithLp.toLp_sub,
    PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
  generalize (2 : ℝ) ^ (-n) = s at *
  rw [Real.sqrt_lt' (by positivity)]
  have hterm : ∀ k : Fin d, (y k - ((i k : ℝ) + 1 / 2) * s) ^ 2 ≤ s ^ 2 / 4 := fun k => by
    obtain ⟨h1, h2⟩ := hy k
    nlinarith
  calc ∑ k, (y k - ((i k : ℝ) + 1 / 2) * s) ^ 2
      ≤ ∑ _k : Fin d, s ^ 2 / 4 := Finset.sum_le_sum fun k _ => hterm k
    _ = d * (s ^ 2 / 4) := by simp
    _ < (((d : ℝ) + 1) * s) ^ 2 := by nlinarith [mul_pos hs hs]

theorem volume_cubeBall (n : ℤ) (i : Fin d → ℤ) :
    volume (euclBallL2 (cubeBallCenter n i) (((d : ℝ) + 1) * (2 : ℝ) ^ (-n))) =
      (ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d) * volume (dyadicCube d n i) := by
  rw [volume_euclBall _ (by positivity), volume_dyadicCube, mul_pow,
    ENNReal.ofReal_mul (by positivity)]
  ring

/-- The pointwise inequality `f^# ≤ N f^♯` (dyadic cubes and balls in `ℝ^d`), Krylov's proof
of Theorem 3.3.1 with `C_n(x) ⊂ B_{(d+1)2^{−n}}` and `N = 2|B_{(d+1)2^{−n}}|/|C_n(x)|`. -/
theorem dyadicSharp_le_ballSharp {f : (Fin d → ℝ) → ℝ} (hf : LocallyIntegrable f volume)
    (x : Fin d → ℝ) :
    dyadicSharpR volume (dyadicPartition d) f x ≤
      (2 * (ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d)) * ballSharpR f x := by
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d
  refine iSup_le fun n => ?_
  rw [partCell_dyadic]
  set i := dIndex n x
  set C := dyadicCube d n i
  set r := ((d : ℝ) + 1) * (2 : ℝ) ^ (-n)
  set B := euclBallL2 (cubeBallCenter n i) r
  have hCB : C ⊆ B := dyadicCube_subset_ball n i
  have hxC : x ∈ C := mem_dyadicCube_dIndex n x
  have hr : 0 < r := by positivity
  have hBtop := volume_euclBall_ne_top (cubeBallCenter n i) hr
  have hCm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hsub : C ⊆ Set.pi univ fun k =>
      Icc ((i k : ℝ) * (2 : ℝ) ^ (-n)) (((i k : ℝ) + 1) * (2 : ℝ) ^ (-n)) :=
    pi_mono fun k _ => Ico_subset_Icc_self
  have hCint : IntegrableOn f C volume :=
    (hf.integrableOn_isCompact (isCompact_univ_pi fun k => isCompact_Icc)).mono_set hsub
  have hcongr : ⨍⁻ y in C, ‖f y - condAvgR volume (dyadicPartition d) f n y‖ₑ =
      ⨍⁻ y in C, ‖f y - ⨍ v in C, f v‖ₑ := by
    simp only [setLAverage_eq]
    congr 1
    refine setLIntegral_congr_fun hCm fun y hy => ?_
    rw [condAvgR, partCell_dyadic, mem_dyadicCube_iff.1 hy]
  rw [hcongr]
  calc ⨍⁻ y in C, ‖f y - ⨍ v in C, f v‖ₑ
      ≤ 2 * ⨍⁻ y in C, ‖f y - ⨍ v in B, f v‖ₑ :=
        setLAverage_sub_setAverage_le (volume_dyadicCube_ne_zero n i)
          (volume_dyadicCube_ne_top n i) hCint _
    _ ≤ 2 * (N₁ * ⨍⁻ y in B, ‖f y - ⨍ v in B, f v‖ₑ) := by
        gcongr
        exact setLAverage_le_mul_of_subset hCB (volume_cubeBall n i)
          (volume_dyadicCube_ne_zero n i) (volume_dyadicCube_ne_top n i) hBtop _
    _ ≤ 2 * (N₁ * ballSharpR f x) := by
        gcongr
        exact setLAverage_le_ballSharp f hr (hCB hxC)
    _ = _ := by ring

/-- **Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)**, elliptic part. "[...] In particular,
owing to Theorem 2.10, if `p ∈ (1,∞)`, [...] and `f ∈ 𝓛_p`, then [...]
`‖f‖_{𝓛_p} ≤ N‖f^♯‖_{𝓛_p}`, where `N` is independent of `f` [...]."

`𝓛_p = 𝓛_p(ℝ^d)`, `d ≥ 1` (for `d = 0`, `ℝ^0` is a point, `f^♯ = 0`, and the inequality fails
for `f ≠ 0`). -/
theorem thm_3_3_1_elliptic (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume →
      eLpNorm f p volume ≤ N * eLpNorm (ballSharpR f) p volume := by
  have hF := isFiltrationOfPartitions_dyadic hd
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d
  have hN₁ : N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVolume_ne_top
  have h2N₁ : 2 * N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hN₁
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ d : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  refine ⟨(N₂ * (2 * N₁)).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2N₁)]
  calc eLpNorm f p volume
      ≤ N₂ * eLpNorm (dyadicSharpR volume (dyadicPartition d) f) p volume :=
        hF.thm_3_2_10 hp hp' hf
    _ ≤ N₂ * eLpNorm (fun x => (2 * N₁) * ballSharpR f x) p volume := by
        gcongr
        exact eLpNorm_mono_eNorm (hF.measurable_dyadicSharp f).aestronglyMeasurable fun x => by
          simpa using dyadicSharp_le_ballSharp (hf.locallyIntegrable hp.le) x
    _ = _ := by rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]; ring

/-- **Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)**, both parts. "Let
`g ∈ 𝓛_{1,loc}(ℝ^{d+1})`; then `g^# ≤ N g^♯`, where the constant `N` is independent of `g`.
In particular, owing to Theorem 2.10, if `p ∈ (1,∞)`, `g ∈ 𝓛_p(ℝ^{d+1})`, and `f ∈ 𝓛_p`, then
`‖g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^♯‖_{𝓛_p(ℝ^{d+1})}`, `‖f‖_{𝓛_p} ≤ N‖f^♯‖_{𝓛_p}`, where `N` is
independent of `f` and `g`."

`g^#` is relative to the parabolic dyadic cubes (Example 3.1.3); `𝓛_p = 𝓛_p(ℝ^d)`, `d ≥ 1`. -/
theorem thm_3_3_1_full (hd : 0 < d) :
    (∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℝ, LocallyIntegrable g volume → ∀ z,
      dyadicSharpR volume (parabolicDyadicPartition d) g z ≤ N * cylSharpR g z) ∧
    ∀ p : ℝ≥0∞, 1 < p → p ≠ ∞ → ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℝ, MemLp g p volume →
        eLpNorm g p volume ≤ N * eLpNorm (cylSharpR g) p volume) ∧
      ∀ f : (Fin d → ℝ) → ℝ, MemLp f p volume →
        eLpNorm f p volume ≤ N * eLpNorm (ballSharpR f) p volume := by
  refine ⟨(thm_3_3_1 d).1, fun p hp hp' => ?_⟩
  obtain ⟨N₁, h₁⟩ := (thm_3_3_1 d).2 p hp hp'
  obtain ⟨N₂, h₂⟩ := thm_3_3_1_elliptic hd hp hp'
  refine ⟨max N₁ N₂, fun g hg => (h₁ g hg).trans ?_, fun f hf => (h₂ f hf).trans ?_⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

end ReactionDiffusionLib.Krylov

end
