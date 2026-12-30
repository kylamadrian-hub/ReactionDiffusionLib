/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.I.Thm1_3
public import ReactionDiffusionLib.Papers.LiuLiuLam.I.Thm1_4
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Thm1_3
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.Thm1_5
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.Thm1_2
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmA
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmB
public import ReactionDiffusionLib.Papers.LiuLiuLam.III.ThmC
import ReactionDiffusionLib.Competition.Internal.ExistsLVClassical2
import ReactionDiffusionLib.Competition.Internal.N.ExistsLVnClassical
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ISwap

/-!
# Liu–Liu–Lam I–III: non-vacuity

Lean evidence that the hypotheses of the eight theorems of `Papers/LiuLiuLam/` are jointly
satisfiable and that their conclusions are informative. Each witness applies the theorem to
concrete parameters and data, with an actual bounded classical solution
(`ReactionDiffusionLib.Competition.Internal.exists_isLVClassicalSolution` for two species,
`ReactionDiffusionLib.Competition.Internal.N.exists_isLVnClassicalSolution` for three), and
derives instances of its main conclusions (speed bounds and zone limits) on nonempty ranges.

* `partI_thm1_3_nonvacuous`: I, Theorem 1.3 with `d = 2`, `r = 1`, `a = b = 1/2`.
* `partI_thm1_4_nonvacuous`: I, Theorem 1.4 with `d = r = 1`, `a = b = 1/2`.
* `partII_thm1_3_nonvacuous`: II, Theorem 1.3 with `d = r = 4`, `a = b = 1/2`, rates `1, 1, 1`
  (`σ₁ = 8 > 2 = σ₂`).
* `partII_thm1_5_nonvacuous`: II, Theorem 1.5 with `d = r = 1`, `a = b = 1/2`, rates `1, 1, 1`
  (`σ₁ = σ₂ = 2`).
* `partIII_thmB_nonvacuous`: III, Theorem B with `d₁ = 1`, `d₃ = 1/4`, `r₁ = 4`, `r₃ = 1`,
  `a₁₂ = a₁₃ = a₂₃ = 2`, `a₂₁ = a₃₁ = a₃₂ = 1/4`, tent-shaped data.
* `partIII_thm1_2_nonvacuous`, `partIII_thmA_nonvacuous` (for every `a₂₃ ≥ 3/4 = 1 − a₂₁`,
  including the borderline case `a₂₃ = 3/4`): III, Theorems 1.2 and A at the same kind of
  parameters.
  These two take as a hypothesis `hlin`, the condition `ĉ_LLW ≤ 2√(1 − a₂₁)` of Theorem 1.2 at
  these parameters (here `a₂₁a₁₂ = 1/2 < 1`, a case of linear determinacy by III, Remark 1.3,
  citing Lewis–Li–Weinberger (2002), Theorem 2.1); the library has no linear-determinacy theorem.
  Theorem A does not assume `hlin`; it is used only to produce `(H_{c₁,c₂,λ})` through
  Theorem 1.2.
* `partIII_thmC_nonvacuous`: III, Theorem C with `a₃₁ > a₃₂` and `λ = ∞`: a solution of (1.9)
  exists and `s_nlp = √15/4`.

## References

* Q. Liu, S. Liu, K.-Y. Lam, *Asymptotic spreading of interacting species with multiple fronts I:
  a geometric optics approach* (arXiv:1908.05025v2), and *II: exponentially decaying initial
  data* (arXiv:1908.05026v3); *Stacked invasion waves in a competition–diffusion model with three
  species* (arXiv:1910.04217v2).
-/

public section

namespace LiuLiuLam.NonVacuity

open Filter ReactionDiffusionLib.Competition ReactionDiffusionLib.Spreading
open scoped ENNReal

section PartsIandII

open LiuLiuLam.I LiuLiuLam.II

noncomputable def u0I (x : ℝ) : ℝ := max 0 (min 1 (1 - x))
noncomputable def v0I (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem cont_u0I : Continuous u0I :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_id))
theorem cont_v0I : Continuous v0I :=
  continuous_const.max (continuous_const.sub continuous_abs)
theorem mem_u0I (x : ℝ) : u0I x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
theorem mem_v0I (x : ℝ) : v0I x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg x])⟩

theorem hHI : SatisfiesHInfty u0I v0I := by
  refine ⟨cont_u0I, mem_u0I, cont_v0I, mem_v0I,
    ⟨1, one_pos, 1, one_pos, fun x hx => ?_, fun x hx => ?_⟩, ?_, ?_⟩
  · refine ⟨?_, (mem_u0I x).2⟩
    unfold u0I; rw [min_eq_left (by linarith)]; exact le_max_right _ _
  · unfold u0I; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
  · intro h; have := congrFun h 0; simp [v0I] at this
  · refine HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun x hx => ?_
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    unfold v0I; apply max_eq_left
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- I Theorem 1.3 at `d = 2, r = 1, a = b = 1/2` (`dr = 2 > 1`): a real solution, and every
zone of the conclusion instantiated on a nonempty range. -/
theorem partI_thm1_3_nonvacuous : ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution 2 1 (1/2) (1/2) u0I v0I u v ∧
    (llwTildeSpeeds 2 1 (1/2) (1/2)).Nonempty ∧ (llwSpeeds 2 1 (1/2) (1/2)).Nonempty ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (2 * Real.sqrt (2 * 1) + 1) * t < x → |u t x| + |v t x| ≤ η) ∧
    ((5/2 : ℝ) < 2 * Real.sqrt (2 * 1) - 1/10 ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (5/2) * t < x → x < (2 * Real.sqrt (2 * 1) - 1/10) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (-1) * t < x → x < Real.sqrt (1 - 1/2) * t →
      |u t x - (1 - 1/2) / (1 - 1/2 * (1/2))| + |v t x - (1 - 1/2) / (1 - 1/2 * (1/2))| ≤ η) ∧
    (∃ cm : ℝ, ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨u, v, hsol, -⟩ := ReactionDiffusionLib.Competition.Internal.exists_isLVClassicalSolution
    (d := 2) (r := 1) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cont_u0I cont_v0I mem_u0I mem_v0I
  obtain ⟨⟨hne, hlow, -, -, hdisj, ⟨hcn, hW⟩, -⟩, hahead, hmid, hco, hleft⟩ :=
    LiuLiuLam.I.thm1_3 (d := 2) (r := 1) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hHI hsol
  have hs2 : (1.3 : ℝ) < Real.sqrt (2 * 1) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : Real.sqrt (2 * 1 * (1 - 1/2)) = 1 := by norm_num
  have hpos : 0 < Real.sqrt (1 - 1/2 : ℝ) := Real.sqrt_pos.2 (by norm_num)
  obtain ⟨c', hc'W, hc'⟩ := hW (5/2) (by norm_num)
  refine ⟨u, v, hsol, hne, ⟨c', hc'W⟩, fun η hη => hahead 1 one_pos η hη,
    ⟨by linarith, fun η hη => hmid (5/2) (by linarith) ⟨c', hc'W, hc'⟩ (1/10) (by norm_num) η hη⟩,
    fun η hη => hco (-1) (Real.sqrt (1 - 1/2)) ⟨2, by norm_num, fun c hc => ?_⟩ ?_ η hη, ?_⟩
  · have := hlow c hc; rw [h1] at this; linarith
  · rcases hdisj with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨2 * Real.sqrt (1 - 1/2), by linarith, h⟩
  · obtain ⟨c₁, hc₁⟩ := hne
    exact ⟨-(c₁ + 1), fun η hη => hleft (-(c₁ + 1)) ⟨c₁, hc₁, by linarith⟩ η hη⟩

/-- I Theorem 1.4 at `d = r = 1, a = b = 1/2` (`dr = 1`). -/
theorem partI_thm1_4_nonvacuous : ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution 1 1 (1/2) (1/2) u0I v0I u v ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + 1) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, -Real.sqrt (1 * 1 * (1 - 1/2)) * t < x →
      x < (2 - 1) * t →
      |u t x - (1 - 1/2) / (1 - 1/2 * (1/2))| + |v t x - (1 - 1/2) / (1 - 1/2 * (1/2))| ≤ η) ∧
    (∃ cm : ℝ, ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨u, v, hsol, -⟩ := ReactionDiffusionLib.Competition.Internal.exists_isLVClassicalSolution
    (d := 1) (r := 1) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cont_u0I cont_v0I mem_u0I mem_v0I
  obtain ⟨hahead, hco, hleft⟩ :=
    LiuLiuLam.I.thm1_4 (d := 1) (r := 1) (a := 1/2) (b := 1/2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hHI hsol
  have hpos : 0 < Real.sqrt (1 * 1 * (1 - 1/2) : ℝ) := Real.sqrt_pos.2 (by norm_num)
  refine ⟨u, v, hsol, fun η hη => hahead 1 one_pos η hη,
    fun η hη => hco (-Real.sqrt (1 * 1 * (1 - 1/2)))
      ⟨2 * Real.sqrt (1 * 1 * (1 - 1/2)), by linarith, fun c hc => ?_⟩ 1 one_pos η hη, ?_⟩
  · exact LiuLiuLam.Internal.PartI.le_of_mem_llwTildeSpeeds (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc
  · obtain ⟨c₁, hc₁⟩ := LiuLiuLam.Internal.PartI.llwTildeSpeeds_nonempty (d := 1) (r := 1)
      (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    exact ⟨-(c₁ + 1), fun η hη => hleft (-(c₁ + 1)) ⟨c₁, hc₁, by linarith⟩ η hη⟩

noncomputable def u0II (x : ℝ) : ℝ := min 1 (Real.exp (-x))
noncomputable def v0II (x : ℝ) : ℝ := Real.exp (-|x|)

theorem cont_u0II : Continuous u0II :=
  continuous_const.min (Real.continuous_exp.comp continuous_neg)
theorem cont_v0II : Continuous v0II :=
  Real.continuous_exp.comp continuous_abs.neg
theorem mem_u0II (x : ℝ) : u0II x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (Real.exp_pos _).le, min_le_left _ _⟩
theorem mem_v0II (x : ℝ) : v0II x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (by linarith [abs_nonneg x])⟩

theorem hHII : SatisfiesHLambda 1 1 1 u0II v0II := by
  refine ⟨cont_u0II, mem_u0II, cont_v0II, mem_v0II,
    fun x => ⟨lt_min one_pos (Real.exp_pos _), Real.exp_pos _⟩, one_pos, one_pos, one_pos,
    ⟨1, one_pos, fun x hx => ?_⟩, ⟨1, 1, one_pos, ?_⟩, ⟨1, 1, one_pos, ?_⟩, ⟨1, 1, one_pos, ?_⟩⟩
  · unfold u0II; rw [min_eq_left (Real.one_le_exp (by linarith))]
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold u0II
    rw [min_eq_right (Real.exp_le_one_iff.2 (by linarith)), one_mul, ← Real.exp_add]
    simp
  · filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    unfold v0II
    rw [abs_of_nonpos hx, one_mul, ← Real.exp_add]
    simp
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    unfold v0II
    rw [abs_of_nonneg hx, one_mul, ← Real.exp_add]
    simp

theorem sigma1_441 : sigma1 4 4 1 = 8 := by
  unfold sigma1; norm_num
theorem sigma1_111 : sigma1 1 1 1 = 2 := by
  unfold sigma1; norm_num
theorem sigma2_1 : sigma2 1 = 2 := by
  unfold sigma2; norm_num

/-- II Theorem 1.3 at `d = r = 4`, `a = b = 1/2`, rates `1, 1, 1` (`σ₁ = 8 > 2 = σ₂`). -/
theorem partII_thm1_3_nonvacuous : ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution 4 4 (1/2) (1/2) u0II v0II u v ∧
    (llwTildeSpeeds 4 4 (1/2) (1/2)).Nonempty ∧ (llwSpeeds 4 4 (1/2) (1/2)).Nonempty ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (8 + 1) * t < x → |u t x| + |v t x| ≤ η) ∧
    (∃ c₀ < (8 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
      x < (8 - (8 - c₀) / 2) * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∃ cm < (0 : ℝ), ∃ cp > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, cm * t < x →
      x < cp * t →
      |u t x - (1 - 1/2) / (1 - 1/2 * (1/2))| + |v t x - (1 - 1/2) / (1 - 1/2 * (1/2))| ≤ η) ∧
    (∃ cm : ℝ, ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨u, v, hsol, -⟩ := ReactionDiffusionLib.Competition.Internal.exists_isLVClassicalSolution
    (d := 4) (r := 4) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cont_u0II cont_v0II mem_u0II mem_v0II
  obtain ⟨⟨hne, h3, h2, hc, c', hc'W, hc'⟩, hahead, hmid, hco, hleft⟩ :=
    LiuLiuLam.II.thm1_3 (d := 4) (r := 4) (a := 1/2) (b := 1/2)
      (lu := 1) (lvp := 1) (lvm := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [sigma1_441, sigma2_1]; norm_num) hHII hsol
  rw [sigma1_441] at hahead hmid hc hc'
  refine ⟨u, v, hsol, hne, ⟨c', hc'W⟩, fun η hη => hahead 1 one_pos η hη, ?_, ?_, ?_⟩
  · set c₀ := (max (cHatNlp (1/2) 8 1) c' + 8) / 2
    have hm1 := le_max_left (cHatNlp (1/2) 8 1) c'
    have hm2 := le_max_right (cHatNlp (1/2) 8 1) c'
    refine ⟨c₀, by simp only [c₀]; linarith [max_lt hc hc'], fun η hη => ?_⟩
    have hlt : max (cHatNlp (1/2) 8 1) c' < 8 := max_lt hc hc'
    exact hmid c₀ (by simp only [c₀]; linarith) ⟨c', hc'W, by simp only [c₀]; linarith⟩
      ((8 - c₀) / 2) (by simp only [c₀]; linarith) η hη
  · obtain ⟨m, hm, hm3⟩ : ∃ m > (0 : ℝ),
        (m < sigma3 4 4 (1/2) 1 ∨ ∃ c₁ > m, ∀ c' ∈ llwTildeSpeeds 4 4 (1/2) (1/2), c₁ ≤ c') := by
      rcases h3 with h | ⟨c₁, hc₁, h⟩
      · exact ⟨sigma3 4 4 (1/2) 1 / 2, by linarith, Or.inl (by linarith)⟩
      · exact ⟨c₁ / 2, by linarith, Or.inr ⟨c₁, by linarith, h⟩⟩
    obtain ⟨p, hp, hp2⟩ : ∃ p > (0 : ℝ),
        (p < cHatNlp (1/2) (sigma1 4 4 1) 1 ∨
          ∃ c₁ > p, ∀ c' ∈ llwSpeeds 4 4 (1/2) (1/2), c₁ ≤ c') := by
      rcases h2 with h | ⟨c₁, hc₁, h⟩
      · exact ⟨cHatNlp (1/2) (sigma1 4 4 1) 1 / 2, by linarith, Or.inl (by linarith)⟩
      · exact ⟨c₁ / 2, by linarith, Or.inr ⟨c₁, by linarith, h⟩⟩
    refine ⟨-m, by linarith, p, hp, fun η hη => hco (-m) p (by simpa using hm3) ?_ η hη⟩
    exact hp2
  · obtain ⟨c₁, hc₁⟩ := hne
    refine ⟨-(max (sigma3 4 4 (1/2) 1) c₁ + 1), fun η hη => hleft _ ?_ ⟨c₁, hc₁, ?_⟩ η hη⟩
    · linarith [le_max_left (sigma3 4 4 (1/2) 1) c₁]
    · linarith [le_max_right (sigma3 4 4 (1/2) 1) c₁]

/-- II Theorem 1.5 at `d = r = 1`, `a = b = 1/2`, rates `1, 1, 1` (`σ₁ = σ₂ = 2`). -/
theorem partII_thm1_5_nonvacuous : ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution 1 1 (1/2) (1/2) u0II v0II u v ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + 1) * t < x → |u t x| + |v t x| ≤ η) ∧
    (0 < sigma3 1 1 (1/2) 1 ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      -(sigma3 1 1 (1/2) 1 / 2) * t < x → x < (2 - 1) * t →
      |u t x - (1 - 1/2) / (1 - 1/2 * (1/2))| + |v t x - (1 - 1/2) / (1 - 1/2 * (1/2))| ≤ η) ∧
    (∃ cm : ℝ, ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < cm * t → |u t x - 1| + |v t x| ≤ η) := by
  obtain ⟨u, v, hsol, -⟩ := ReactionDiffusionLib.Competition.Internal.exists_isLVClassicalSolution
    (d := 1) (r := 1) (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) cont_u0II cont_v0II mem_u0II mem_v0II
  obtain ⟨hahead, hco, hleft⟩ :=
    LiuLiuLam.II.thm1_5 (d := 1) (r := 1) (a := 1/2) (b := 1/2)
      (lu := 1) (lvp := 1) (lvm := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [sigma1_111, sigma2_1]) hHII hsol
  rw [sigma1_111] at hahead hco
  have hmin : 0 < min (1 : ℝ) (Real.sqrt (1 * (1 - 1/2) / 1)) :=
    lt_min one_pos (Real.sqrt_pos.2 (by norm_num))
  have hs3 : 0 < sigma3 1 1 (1/2) 1 := by
    unfold sigma3
    exact add_pos (mul_pos one_pos hmin) (div_pos (by norm_num) hmin)
  refine ⟨u, v, hsol, fun η hη => hahead 1 one_pos η hη,
    ⟨hs3, fun η hη => hco _ (Or.inl (by linarith)) 1 one_pos η hη⟩, ?_⟩
  obtain ⟨c₁, hc₁⟩ := LiuLiuLam.Internal.PartI.llwTildeSpeeds_nonempty (d := 1) (r := 1)
    (a := 1/2) (b := 1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  refine ⟨-(max (sigma3 1 1 (1/2) 1) c₁ + 1), fun η hη => hleft _ ?_ ⟨c₁, hc₁, ?_⟩ η hη⟩
  · linarith [le_max_left (sigma3 1 1 (1/2) 1) c₁]
  · linarith [le_max_right (sigma3 1 1 (1/2) 1) c₁]


end PartsIandII

section PartIII

open LiuLiuLam.III

/-- Tent data. -/
noncomputable def tent : ℝ → ℝ := fun x => max 0 (1 - |x|)

lemma tent_cont : Continuous tent := by unfold tent; fun_prop
lemma tent_mem (x : ℝ) : tent x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg x])⟩
lemma tent_ne : tent ≠ 0 := fun h => by
  have := congrFun h 0; simp [tent] at this
lemma tent_cpt : HasCompactSupport tent :=
  HasCompactSupport.intro (isCompact_Icc (a := -1) (b := 1)) fun x hx => by
    simp only [Set.mem_Icc, not_and_or, not_le] at hx
    simp only [tent]
    apply max_eq_left
    rcases hx with hx | hx
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith

/-- Parameters: d₁ = 1, d₃ = 1/4, r₁ = 4, r₃ = 1, a₁₂ = a₁₃ = a₂₃ = 2, a₂₁ = a₃₁ = a₃₂ = 1/4. -/
lemma exists_sol_B : ∃ u, IsSolution 1 (1/4) 4 1 2 2 (1/4) 2 (1/4) (1/4) (fun _ => tent) u := by
  obtain ⟨u, hu, -⟩ := ReactionDiffusionLib.Competition.Internal.N.exists_isLVnClassicalSolution
    (n := 3) (d := ![1, 1, 1/4]) (r := ![4, 1, 1])
    (A := ![![1, 2, 2], ![1/4, 1, 2], ![1/4, 1/4, 1]]) (u₀ := fun _ => tent)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num)
    (by intro i; fin_cases i <;> norm_num) (fun _ => tent_cont)
    (by intro i x; fin_cases i <;> simpa using tent_mem x)
  exact ⟨u, hu⟩

lemma sqrt_quarter : Real.sqrt (1/4 : ℝ) = 1/2 := by
  rw [show (1/4 : ℝ) = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Theorem B instance: a real solution, `c̲₃ > 1/2`, and `(u₁,u₂,u₃) → (0,0,1)` on
`0 < x < t/2`. -/
theorem partIII_thmB_nonvacuous : ∃ u : Fin 3 → ℝ → ℝ → ℝ,
    IsSolution 1 (1/4) 4 1 2 2 (1/4) 2 (1/4) (1/4) (fun _ => tent) u ∧
    (∃ c' ∈ lowerSpeedSet (u 2), (1/2 : ℝ) < c') ∧
    ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 < x → x < 1/2 * t →
      |u 0 t x| + |u 1 t x| + |u 2 t x - 1| ≤ η := by
  obtain ⟨u, hu⟩ := exists_sol_B
  obtain ⟨h1, h2⟩ := LiuLiuLam.III.thmB
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ => ⟨tent_cont, tent_mem⟩) tent_ne hu
  have hm : (1/2 : ℝ) < 2 * Real.sqrt (1/4 * 1) * Real.sqrt (1 - 1/4 - 1/4) := by
    rw [show (1/4 : ℝ) * 1 = 1/4 by norm_num, sqrt_quarter,
      show (1 : ℝ) - 1/4 - 1/4 = 1/2 by norm_num]
    have : (1/2 : ℝ) < Real.sqrt (1/2) := Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
    linarith
  obtain hc := h1 (1/2) hm
  exact ⟨u, hu, hc, h2 (1/2) hc⟩

lemma satH : SatisfiesH ⊤ (fun _ => tent) :=
  ⟨fun _ => ⟨tent_cont, tent_mem⟩, fun _ _ => ⟨tent_ne, tent_cpt⟩, by
    rw [ite_eq_left rfl]; exact ⟨tent_ne, tent_cpt⟩⟩

lemma sigma3_val : sigma3 (1/4) 1 ⊤ = 1 := by
  simp only [sigma3, not_lt.2 le_top, ite_false, show (1/4 : ℝ) * 1 = 1/4 by norm_num,
    sqrt_quarter]
  norm_num

lemma sHat_val : sHatNlp (1/4) (2 * Real.sqrt (1 * 4)) = 2 * Real.sqrt (1 - 1/4) := by
  have h2 : Real.sqrt (1 * 4 : ℝ) = 2 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (1 - 1/4 : ℝ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [sHatNlp, h2, sqrt_quarter, ite_eq_right (by linarith)]

/-- Theorem 1.2 instance (relative to the source hypothesis `ĉ_LLW ≤ 2√(1 − a₂₁)` at these
parameters): `c̄₃ < 2`, and `(u₁,u₂) → (1,0)` on `(2√(3/4) + ε)t < x < (4 − ε)t`. -/
theorem partIII_thm1_2_nonvacuous (hlin : ∀ c > 2 * Real.sqrt (1 - 1 / 4),
      ∃ c' ∈ LiuLiuLam.III.hatLlwSpeeds 1 4 2 (1 / 4), c' < c) :
    ∃ u : Fin 3 → ℝ → ℝ → ℝ,
    IsSolution 1 (1/4) 4 1 2 2 (1/4) 2 (1/4) (1/4) (fun _ => tent) u ∧
    (∃ c' ∈ upperSpeedSet (u 2), c' < 2) ∧
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (2 * Real.sqrt (1 - 1/4) + ε) * t < x → x < (4 - ε) * t →
      |u 0 t x - 1| + |u 1 t x| ≤ η := by
  obtain ⟨u, hu⟩ := exists_sol_B
  have hσ : sigma3 (1/4) 1 ⊤ < sHatNlp (1/4) (2 * Real.sqrt (1 * 4)) := by
    rw [sigma3_val, sHat_val]
    have : (1/2 : ℝ) < Real.sqrt (1 - 1/4) := Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
    linarith
  obtain ⟨h1, h2⟩ := LiuLiuLam.III.thm1_2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlin ENNReal.zero_lt_top satH hσ hu
  have h4 : 2 * Real.sqrt (1 * 4 : ℝ) = 4 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  refine ⟨u, hu, h1 2 (by rw [sigma3_val]; norm_num), ?_⟩
  have hmid := h2.2.2.2.1
  rw [sHat_val, h4] at hmid
  exact hmid

lemma c₂_val : (1 : ℝ) < 2 * Real.sqrt (1 - 1/4) := by
  have : (1/2 : ℝ) < Real.sqrt (1 - 1/4) := Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
  linarith

lemma c₂_lt : 2 * Real.sqrt (1 - 1/4 : ℝ) < 2 * Real.sqrt (1 * 4) := by
  have h2 : Real.sqrt (1 * 4 : ℝ) = 2 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : Real.sqrt (1 - 1/4 : ℝ) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [h2]; linarith

/-- A real solution: `d₁ = 1, d₃ = 1/4, r₁ = 4, r₃ = 1, a₁₂ = a₁₃ = 2, a₂₁ = 1/4`, `a₂₃` free
in `(0, 1]`-or-larger (positive), `a₃₁ = 1/8, a₃₂ = 1/4`. -/
lemma exists_sol_A (a₂₃ : ℝ) (h : 0 < a₂₃) :
    ∃ u, IsSolution 1 (1/4) 4 1 2 2 (1/4) a₂₃ (1/8) (1/4) (fun _ => tent) u := by
  obtain ⟨u, hu, -⟩ := ReactionDiffusionLib.Competition.Internal.N.exists_isLVnClassicalSolution
    (n := 3) (d := ![1, 1, 1/4]) (r := ![4, 1, 1])
    (A := ![![1, 2, 2], ![1/4, 1, a₂₃], ![1/8, 1/4, 1]]) (u₀ := fun _ => tent)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)
    (by intro i j; fin_cases i <;> fin_cases j <;> simp; linarith)
    (by intro i; fin_cases i <;> norm_num) (fun _ => tent_cont)
    (by intro i x; fin_cases i <;> simpa using tent_mem x)
  exact ⟨u, hu⟩

/-- Theorem A instance (relative to the hypothesis `hlin` of Theorem 1.2 at these
parameters), for any `a₂₃ ≥ 3/4 = 1 − a₂₁` (`a₂₃ = 3/4` is the borderline case): a real
solution with `c̲₃ > 1/2`, persistence of `u₃` on `0 ≤ x < t/2`, a solution `ρ`
of (1.9) with `s_nlp < c₂`, a wave speed of (1.11) below `c₂`, `c̄₃ < c₂ = √3`, and
`(u₁,u₂,u₃) → (0,1,0)` on `c₀t < x < (c₂ − ε)t` for some `c₀ < c₂`. -/
theorem partIII_thmA_nonvacuous (a₂₃ : ℝ) (h : 3 / 4 ≤ a₂₃)
    (hlin : ∀ c > 2 * Real.sqrt (1 - 1 / 4),
      ∃ c' ∈ LiuLiuLam.III.hatLlwSpeeds 1 4 2 (1 / 4), c' < c) :
    ∃ u : Fin 3 → ℝ → ℝ → ℝ,
    IsSolution 1 (1/4) 4 1 2 2 (1/4) a₂₃ (1/8) (1/4) (fun _ => tent) u ∧
    SatisfiesHc1c2 (1/4) 1 4 (2 * Real.sqrt (1 - 1/4)) ⊤ (fun _ => tent) u ∧
    (∃ c' ∈ lowerSpeedSet (u 2), (1/2 : ℝ) < c') ∧
    (∃ δ > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < 1/2 * t → δ ≤ u 2 t x) ∧
    (∃ ρ, IsRhoNlp (1/4) 1 (1/8) (1/4) 4 (2 * Real.sqrt (1 - 1/4)) ⊤ ρ ∧
      sSup {s | 0 ≤ s ∧ ρ s = 0} < 2 * Real.sqrt (1 - 1/4)) ∧
    (∃ c' ∈ llwSpeeds3 (1/4) 1 (1/4) a₂₃ (1/4), c' < 2 * Real.sqrt (1 - 1/4)) ∧
    ∃ c₀ < 2 * Real.sqrt (1 - 1/4), ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ),
      ∀ᶠ t in atTop, ∀ x, c₀ * t < x → x < (2 * Real.sqrt (1 - 1/4) - ε) * t →
        |u 0 t x| + |u 1 t x - 1| + |u 2 t x| ≤ η := by
  have ha : (0 : ℝ) < a₂₃ := by linarith
  obtain ⟨u, hu⟩ := exists_sol_A a₂₃ ha
  have hσ : sigma3 (1/4) 1 ⊤ < sHatNlp (1/4) (2 * Real.sqrt (1 * 4)) := by
    rw [sigma3_val, sHat_val]; exact c₂_val
  obtain ⟨-, hH⟩ := LiuLiuLam.III.thm1_2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hlin ENNReal.zero_lt_top satH hσ hu
  have h4 : 2 * Real.sqrt (1 * 4 : ℝ) = 4 := by
    rw [show (1 * 4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  rw [sHat_val, h4] at hH
  have hc₂ : (0 : ℝ) < 2 * Real.sqrt (1 - 1/4) := by linarith [c₂_val]
  have hc : 2 * Real.sqrt (1 - 1/4 : ℝ) < 4 := by have := c₂_lt; rwa [h4] at this
  obtain ⟨⟨h1, h2, -, -, h5, h6⟩, hρ⟩ := LiuLiuLam.III.thmA
    (d₁ := 1) (d₃ := 1/4) (r₁ := 4) (r₃ := 1) (a₁₂ := 2) (a₁₃ := 2) (a₂₁ := 1/4) (a₂₃ := a₂₃)
    (a₃₁ := 1/8) (a₃₂ := 1/4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) ha (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) rfl (by norm_num) hc₂ hc ENNReal.zero_lt_top
    hu hH
  have hm : (1/2 : ℝ) < 2 * Real.sqrt (1/4 * 1 * (1 - 1/8 - 1/4)) := by
    have : (1/4 : ℝ) < Real.sqrt (1/4 * 1 * (1 - 1/8 - 1/4)) :=
      Real.lt_sqrt (by norm_num) |>.2 (by norm_num)
    linarith
  obtain ⟨cl, hcl, hcl2⟩ := h1 (1/2) hm
  obtain ⟨ρ, hρ0⟩ := (LiuLiuLam.III.thmC
    (d₃ := 1/4) (r₃ := 1) (a₃₁ := 1/8) (a₃₂ := 1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hc₂ hc ENNReal.zero_lt_top
    (by rw [sigma3_val]; exact c₂_val)).1
  obtain ⟨hup, ⟨hs, hW⟩, -⟩ := hρ ρ hρ0
  obtain ⟨cu, hcu, hcu2⟩ := hup _ hs hW
  refine ⟨u, hu, hH, ⟨cl, hcl, hcl2⟩, h6 (1/2) ⟨cl, hcl, hcl2⟩, ⟨ρ, hρ0, hs⟩, hW,
    (cu + 2 * Real.sqrt (1 - 1/4)) / 2, by linarith, fun ε hε η hη => ?_⟩
  exact h5 _ ⟨cu, hcu, by linarith⟩ ε hε η hη


/-- Theorem C with `a₃₁ > a₃₂`: `d₃ = 1`, `r₃ = 1/4`, `a₃₁ = 1/4`, `a₃₂ = 1/16`, `c₁ = 4`,
`c₂ = 2`, `λ = ∞`. A solution of (1.9) exists, and `s_nlp = √15/4` for every solution (the third
branch of (1.17), `2√(d₃r₃(1 − a₃₂))`). -/
theorem partIII_thmC_nonvacuous : (∃ ρ : ℝ → ℝ, IsRhoNlp 1 (1/4) (1/4) (1/16) 4 2 ⊤ ρ) ∧
    ∀ ρ : ℝ → ℝ, IsRhoNlp 1 (1/4) (1/4) (1/16) 4 2 ⊤ ρ →
      sSup {s | 0 ≤ s ∧ ρ s = 0} = Real.sqrt 15 / 4 := by
  have hσ : sigma3 1 (1/4) ⊤ < 2 := by
    have h : Real.sqrt (1 * (1/4 : ℝ)) = 1/2 := by
      rw [show (1 : ℝ) * (1/4) = (1/2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [sigma3, not_lt.2 le_top, ite_false, h]; norm_num
  obtain ⟨hex, hall⟩ := LiuLiuLam.III.thmC
    (d₃ := 1) (r₃ := 1/4) (a₃₁ := 1/4) (a₃₂ := 1/16) (c₁ := 4) (c₂ := 2) (lam := ⊤)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) ENNReal.zero_lt_top hσ
  have hζ : zeta1 1 (1/4) (1/4) 4 ⊤ = 7/4 := by
    have h : Real.sqrt ((1/4 : ℝ) * (1/4) / 1) = 1/4 := by
      rw [show (1/4 : ℝ) * (1/4) / 1 = (1/4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [zeta1, le_top, ite_true, h]; norm_num
  have hF : sNlpFormula 1 (1/4) (1/4) (1/16) 4 2 ⊤ = Real.sqrt 15 / 4 := by
    have h15 : Real.sqrt (1 * (1/4) * (1 - 1/16) : ℝ) = Real.sqrt 15 / 8 := by
      rw [show (1 * (1/4) * (1 - 1/16) : ℝ) = 15 / 8 ^ 2 by norm_num,
        Real.sqrt_div' _ (by norm_num), Real.sqrt_sq (by norm_num)]
    simp only [sNlpFormula, hζ]
    rw [ite_eq_right (by norm_num), ite_eq_right (by norm_num), h15]; ring
  exact ⟨hex, fun ρ h => (hall ρ h).trans hF⟩

end PartIII

end LiuLiuLam.NonVacuity

end
