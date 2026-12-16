/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexEuclidean

/-!
# Krylov, Theorems 3.3.1, 3.3.2 and Corollary 3.3.3 for complex-valued functions

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§3, pp. 87–91; `𝓛_p` consists of complex-valued functions (p. xv). The constants `N` are not
specified in the book.

* `thm_3_3_2_normed`, `thm_3_3_2_elliptic_normed` (any real normed space `E`, from the real
  case applied to `|g|`), `thm_3_3_2_full_complex`.
* `thm_3_3_1_complex`, `thm_3_3_1_elliptic_complex`, `thm_3_3_1_full_complex`.
* `cor_3_3_3_complex`, `cor_3_3_3_elliptic_complex`, `cor_3_3_3_full_complex`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E]

/-- **Krylov, Theorem 3.3.2 (Hardy–Littlewood) (p. 88)**, parabolic part, for `E`-valued `g`
(e.g. `E = ℂ`): `𝕄g ∈ 𝓛_p(ℝ^{d+1})` and `‖𝕄g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g‖_{𝓛_p(ℝ^{d+1})}`. -/
theorem thm_3_3_2_normed (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → E, MemLp g p volume →
      MemLp (cylMaximalV g) p volume ∧
        eLpNorm (cylMaximalV g) p volume ≤ N * eLpNorm g p volume := by
  obtain ⟨N, hN⟩ := thm_3_3_2 d hp hp'
  refine ⟨N, fun g hg => ?_⟩
  have := hN _ hg.norm
  rwa [eLpNorm_norm _ hg.aestronglyMeasurable, ← cylMaximalV_eq_cylMaximal_norm] at this

/-- **Krylov, Theorem 3.3.2 (Hardy–Littlewood) (p. 88)**, elliptic part, for `E`-valued `f`:
`𝕄f ∈ 𝓛_p` and `‖𝕄f‖_{𝓛_p} ≤ N‖f‖_{𝓛_p}`. -/
theorem thm_3_3_2_elliptic_normed (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ f : (Fin d → ℝ) → E, MemLp f p volume →
      MemLp (ballMaximalV f) p volume ∧
        eLpNorm (ballMaximalV f) p volume ≤ N * eLpNorm f p volume := by
  obtain ⟨N, hN⟩ := thm_3_3_2_elliptic d hp hp'
  refine ⟨N, fun f hf => ?_⟩
  have := hN _ hf.norm
  rwa [eLpNorm_norm _ hf.aestronglyMeasurable, ← ballMaximalV_eq_ballMaximal_norm] at this

/-- **Krylov, Theorem 3.3.2 (p. 88)**, both parts, for complex-valued `g` and `f`. "Let
`p ∈ (1,∞)` and `g ∈ 𝓛_p(ℝ^{d+1})` and `f ∈ 𝓛_p`. Then `𝕄g ∈ 𝓛_p(ℝ^{d+1})`, `𝕄f ∈ 𝓛_p`, and
`‖𝕄g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g‖_{𝓛_p(ℝ^{d+1})}`, `‖𝕄f‖_{𝓛_p} ≤ N‖f‖_{𝓛_p}`, (2) where the constants
`N` are independent of `g` and `f`." -/
theorem thm_3_3_2_full_complex (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        MemLp (cylMaximalV g) p volume ∧
          eLpNorm (cylMaximalV g) p volume ≤ N * eLpNorm g p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        MemLp (ballMaximalV f) p volume ∧
          eLpNorm (ballMaximalV f) p volume ≤ N * eLpNorm f p volume := by
  obtain ⟨N₁, h₁⟩ := thm_3_3_2_normed (E := ℂ) d hp hp'
  obtain ⟨N₂, h₂⟩ := thm_3_3_2_elliptic_normed (E := ℂ) d hp hp'
  refine ⟨max N₁ N₂, fun g hg => ⟨(h₁ g hg).1, (h₁ g hg).2.trans ?_⟩,
    fun f hf => ⟨(h₂ f hf).1, (h₂ f hf).2.trans ?_⟩⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

/-- **Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)**, parabolic part, for complex-valued `g`.
"Let `g ∈ 𝓛_{1,loc}(ℝ^{d+1})`; then `g^# ≤ N g^♯`, where the constant `N` is independent of `g`.
In particular, owing to Theorem 2.10, if `p ∈ (1,∞)`, `g ∈ 𝓛_p(ℝ^{d+1})`, [...] then
`‖g‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^♯‖_{𝓛_p(ℝ^{d+1})}` [...] where `N` is independent of [...] `g`." -/
theorem thm_3_3_1_complex (d : ℕ) :
    (∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℂ, LocallyIntegrable g volume → ∀ z,
      dyadicSharpV volume (parabolicDyadicPartition d) g z ≤ N * cylSharpV g z) ∧
    ∀ p : ℝ≥0∞, 1 < p → p ≠ ∞ → ∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
      eLpNorm g p volume ≤ N * eLpNorm (cylSharpV g) p volume := by
  have hF := isFiltrationOfPartitions_parabolicDyadic d
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 2) ^ (d + 2)) * unitBallVolume d
  have hN₁ : N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVolume_ne_top
  have h2N₁ : 2 * N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hN₁
  refine ⟨⟨(2 * N₁).toNNReal, fun g hg z => ?_⟩, fun p hp hp' => ?_⟩
  · rw [ENNReal.coe_toNNReal h2N₁]
    exact dyadicSharpV_le_cylSharpV hg z
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ (d + 2) : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  refine ⟨(N₂ * (2 * N₁)).toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2N₁)]
  calc eLpNorm g p volume
      ≤ N₂ * eLpNorm (dyadicSharpV volume (parabolicDyadicPartition d) g) p volume :=
        hF.thm_3_2_10_complex hp hp' hg
    _ ≤ N₂ * eLpNorm (fun z => (2 * N₁) * cylSharpV g z) p volume := by
        gcongr
        exact eLpNorm_mono_eNorm (hF.measurable_dyadicSharpV g).aestronglyMeasurable fun z => by
          simpa using dyadicSharpV_le_cylSharpV (hg.locallyIntegrable hp.le) z
    _ = _ := by rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]; ring

/-- **Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)**, elliptic part, for complex-valued `f`:
if `p ∈ (1,∞)` and `f ∈ 𝓛_p`, then `‖f‖_{𝓛_p} ≤ N‖f^♯‖_{𝓛_p}`, `N` independent of `f`.
`𝓛_p = 𝓛_p(ℝ^d)`, `d ≥ 1`. -/
theorem thm_3_3_1_elliptic_complex {d : ℕ} (hd : 0 < d) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
      eLpNorm f p volume ≤ N * eLpNorm (ballSharpV f) p volume := by
  have hF := isFiltrationOfPartitions_dyadic hd
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d
  have hN₁ : N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top unitBallVolume_ne_top
  have h2N₁ : 2 * N₁ ≠ ∞ := ENNReal.mul_ne_top ENNReal.ofNat_ne_top hN₁
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ d : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  refine ⟨(N₂ * (2 * N₁)).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h2N₁)]
  calc eLpNorm f p volume
      ≤ N₂ * eLpNorm (dyadicSharpV volume (dyadicPartition d) f) p volume :=
        hF.thm_3_2_10_complex hp hp' hf
    _ ≤ N₂ * eLpNorm (fun x => (2 * N₁) * ballSharpV f x) p volume := by
        gcongr
        exact eLpNorm_mono_eNorm (hF.measurable_dyadicSharpV f).aestronglyMeasurable fun x => by
          simpa using dyadicSharpV_le_ballSharpV (hf.locallyIntegrable hp.le) x
    _ = _ := by rw [eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)]; ring

/-- **Krylov, Theorem 3.3.1 (Fefferman–Stein) (p. 87)**, both parts, for complex-valued `g`
and `f` (`𝓛_p = 𝓛_p(ℝ^d)`, `d ≥ 1`). -/
theorem thm_3_3_1_full_complex {d : ℕ} (hd : 0 < d) :
    (∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℂ, LocallyIntegrable g volume → ∀ z,
      dyadicSharpV volume (parabolicDyadicPartition d) g z ≤ N * cylSharpV g z) ∧
    ∀ p : ℝ≥0∞, 1 < p → p ≠ ∞ → ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        eLpNorm g p volume ≤ N * eLpNorm (cylSharpV g) p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm f p volume ≤ N * eLpNorm (ballSharpV f) p volume := by
  refine ⟨(thm_3_3_1_complex d).1, fun p hp hp' => ?_⟩
  obtain ⟨N₁, h₁⟩ := (thm_3_3_1_complex d).2 p hp hp'
  obtain ⟨N₂, h₂⟩ := thm_3_3_1_elliptic_complex hd hp hp'
  refine ⟨max N₁ N₂, fun g hg => (h₁ g hg).trans ?_, fun f hf => (h₂ f hf).trans ?_⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

/-- **Krylov, Corollary 3.3.3 (p. 90)**, parabolic part, for complex-valued `g`: for
`p ∈ (1,∞)` there is `N = N(d,p)` with `‖g^♯‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^#‖_{𝓛_p(ℝ^{d+1})}` for all
`g ∈ 𝓛_p(ℝ^{d+1})`. -/
theorem cor_3_3_3_complex (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
      eLpNorm (cylSharpV g) p volume ≤
        N * eLpNorm (dyadicSharpV volume (parabolicDyadicPartition d) g) p volume := by
  obtain ⟨N₁, hN₁⟩ := thm_3_3_2_normed (E := ℂ) d hp hp'
  have hF := isFiltrationOfPartitions_parabolicDyadic d
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ (d + 2) : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  have hN₂ : N₂ ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(2 * N₁ * N₂).toNNReal, fun g hg => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top) hN₂)]
  calc eLpNorm (cylSharpV g) p volume
      ≤ eLpNorm (fun z => 2 * cylMaximalV g z) p volume :=
        eLpNorm_mono_eNorm (measurable_cylSharpV g).aestronglyMeasurable fun z => by
          simpa using cylSharpV_le_two_mul_cylMaximalV g z
    _ = 2 * eLpNorm (cylMaximalV g) p volume :=
        eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)
    _ ≤ 2 * (N₁ * eLpNorm g p volume) := by gcongr; exact (hN₁ g hg).2
    _ ≤ 2 * (N₁ * (N₂ * eLpNorm (dyadicSharpV volume (parabolicDyadicPartition d) g) p
          volume)) := by
        gcongr
        exact hF.thm_3_2_10_complex hp hp' hg
    _ = _ := by ring

/-- **Krylov, Corollary 3.3.3 (p. 90)**, elliptic part, for complex-valued `f`:
`‖f^♯‖_{𝓛_p} ≤ N‖f^#‖_{𝓛_p}`, `f^#` relative to the dyadic cubes of `ℝ^d`. -/
theorem cor_3_3_3_elliptic_complex (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0, ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
      eLpNorm (ballSharpV f) p volume ≤
        N * eLpNorm (dyadicSharpV volume (dyadicPartition d) f) p volume := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · exact ⟨0, fun f _ => by simp [ballSharpV_of_eq_zero hd f]⟩
  obtain ⟨N₁, hN₁⟩ := thm_3_3_2_elliptic_normed (E := ℂ) d hp hp'
  have hF := isFiltrationOfPartitions_dyadic hd
  set N₂ : ℝ≥0∞ := ENNReal.ofReal ((2 * (p.toReal / (p.toReal - 1))) ^ p.toReal *
      (((2 ^ d : ℝ≥0) : ℝ)) ^ (p.toReal - 1))
  have hN₂ : N₂ ≠ ∞ := ENNReal.ofReal_ne_top
  refine ⟨(2 * N₁ * N₂).toNNReal, fun f hf => ?_⟩
  rw [ENNReal.coe_toNNReal (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
    ENNReal.coe_ne_top) hN₂)]
  calc eLpNorm (ballSharpV f) p volume
      ≤ eLpNorm (fun x => 2 * ballMaximalV f x) p volume :=
        eLpNorm_mono_eNorm (measurable_ballSharpV f).aestronglyMeasurable fun x => by
          simpa using ballSharpV_le_two_mul_ballMaximalV f x
    _ = 2 * eLpNorm (ballMaximalV f) p volume :=
        eLpNorm_const_mul_ennreal_of_pos (zero_lt_one.trans hp)
    _ ≤ 2 * (N₁ * eLpNorm f p volume) := by gcongr; exact (hN₁ f hf).2
    _ ≤ 2 * (N₁ * (N₂ * eLpNorm (dyadicSharpV volume (dyadicPartition d) f) p volume)) := by
        gcongr
        exact hF.thm_3_2_10_complex hp hp' hf
    _ = _ := by ring

/-- **Krylov, Corollary 3.3.3 (p. 90)**, both parts, for complex-valued `g` and `f`. "For
`p ∈ (1,∞)` there is a constant `N = N(d,p)` such that, for any `g ∈ 𝓛_p(ℝ^{d+1})` and
`f ∈ 𝓛_p`, we have `‖g^♯‖_{𝓛_p(ℝ^{d+1})} ≤ N‖g^#‖_{𝓛_p(ℝ^{d+1})}`,
`‖f^♯‖_{𝓛_p} ≤ N‖f^#‖_{𝓛_p}`." -/
theorem cor_3_3_3_full_complex (d : ℕ) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p ≠ ∞) :
    ∃ N : ℝ≥0,
      (∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p volume →
        eLpNorm (cylSharpV g) p volume ≤
          N * eLpNorm (dyadicSharpV volume (parabolicDyadicPartition d) g) p volume) ∧
      ∀ f : (Fin d → ℝ) → ℂ, MemLp f p volume →
        eLpNorm (ballSharpV f) p volume ≤
          N * eLpNorm (dyadicSharpV volume (dyadicPartition d) f) p volume := by
  obtain ⟨N₁, h₁⟩ := cor_3_3_3_complex d hp hp'
  obtain ⟨N₂, h₂⟩ := cor_3_3_3_elliptic_complex d hp hp'
  refine ⟨max N₁ N₂, fun g hg => (h₁ g hg).trans ?_, fun f hf => (h₂ f hf).trans ?_⟩
  · gcongr
    exact_mod_cast le_max_left N₁ N₂
  · gcongr
    exact_mod_cast le_max_right N₁ N₂

end ReactionDiffusionLib.Krylov

end
