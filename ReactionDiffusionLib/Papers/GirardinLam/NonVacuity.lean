/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_i
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_ii
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_1_iii
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_2
public import ReactionDiffusionLib.Papers.GirardinLam.Thm1_3
import ReactionDiffusionLib.Competition.Internal.ExistsLVClassical2
import ReactionDiffusionLib.Competition.CLLWLtTwo
import ReactionDiffusionLib.Papers.GirardinLam.Internal.SpeedUpperSemicont
import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Thm12Core
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# Girardin–Lam, Theorems 1.1–1.3: non-vacuity

Lean evidence that the hypotheses of `GirardinLam.thm1_1_i`, `GirardinLam.thm1_1_ii`,
`GirardinLam.thm1_1_iii`, `GirardinLam.thm1_2` and `GirardinLam.thm1_3` are jointly satisfiable
and that their conclusions are informative. Each witness applies the theorem to concrete
parameters and data, with an actual bounded classical solution of the Lotka–Volterra system
(`ReactionDiffusionLib.Competition.Internal.exists_isLVClassicalSolution`). The data are the tent
function `max 0 (1 − |x|)` (`tent`), except in Theorem 1.3, whose data are given by the theorem.

* `thm1_1_i_nonvacuous`: Theorem 1.1(1) with `d = r = 1/4`, `a = 1/2`, `b = 2`.
* `thm1_1_ii_thm1_2_nonvacuous`: Theorem 1.1(2) with `d = 1`, `a = 1/4`, `b = 2`, `r` slightly
  above `1`, and Theorem 1.2 in the same regime (`c₂` the supremum of the spreading speeds of `u`,
  `c₁ = 2√(rd)`).
* `thm1_1_iii_nonvacuous`: Theorem 1.1(3) with `d = 1`, `r = 4`, `a = 1/4`, `b = 2`.
* `thm1_3_nonvacuous`: Theorem 1.3 with `d = 1`, `r = a = 1/4`, `b = 2`, `c₂ = 2`, `c₁ = 3`.

## References

* L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors: spreading properties of
  monostable two-species competition–diffusion systems*, Proc. London Math. Soc. (3) 119 (2019),
  1279–1335 (arXiv:1803.00454v5), Theorems 1.1–1.3.
-/

public section

open Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition GirardinLam
  GirardinLam.Internal

namespace GirardinLam.NonVacuity

/-- Tent `max 0 (1 - |x|)`: continuous, `[0,1]`-valued, nonzero, support `[-1,1]`. -/
noncomputable def tent (x : ℝ) : ℝ := max 0 (1 - |x|)

lemma tent_cont : Continuous tent := by unfold tent; fun_prop

lemma tent_mem (x : ℝ) : tent x ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (by linarith [abs_nonneg x])⟩

lemma tent_ne : tent ≠ 0 := by
  intro h; have := congrFun h 0; simp [tent] at this

lemma tent_eq_zero {x : ℝ} (hx : 1 ≤ |x|) : tent x = 0 := by
  simp only [tent]; exact max_eq_left (by linarith)

lemma tent_support : Function.support tent ⊆ Set.Icc (-1) 1 := by
  intro x hx
  by_contra h
  apply hx
  have : 1 ≤ |x| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact tent_eq_zero this

lemma tent_tsupport : tsupport tent ⊆ Set.Icc (-1) 1 :=
  closure_minimal tent_support isClosed_Icc

lemma tent_compact : HasCompactSupport tent :=
  HasCompactSupport.of_support_subset_isCompact isCompact_Icc tent_support

lemma tent_exp_bdd (l : ℝ) : ∀ x, |tent x * exp (l * x)| ≤ exp |l| := by
  intro x
  rw [abs_mul, abs_of_nonneg (tent_mem x).1, abs_of_pos (exp_pos _)]
  by_cases hx : 1 ≤ |x|
  · rw [tent_eq_zero hx, zero_mul]; exact (exp_pos _).le
  · push Not at hx
    have h1 : l * x ≤ |l| := by
      calc l * x ≤ |l * x| := le_abs_self _
        _ = |l| * |x| := abs_mul _ _
        _ ≤ |l| * 1 := mul_le_mul_of_nonneg_left hx.le (abs_nonneg _)
        _ = |l| := mul_one _
    calc tent x * exp (l * x) ≤ 1 * exp |l| :=
          mul_le_mul (tent_mem x).2 (exp_le_exp.2 h1) (exp_pos _).le zero_le_one
      _ = exp |l| := one_mul _

lemma sqrt_quarter : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
  rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Parameters for Theorem 1.1(2): `d = 1`, `a = 1/4`, `b = 2`, `r = (1 + τ)²` with `τ` small; a
nonnegative wave of speed `c < c_nlp` exists (upper semicontinuity of the least speed in `r`, from
the wave of speed `< 2` at `r = 1`). -/
lemma thm1_1_ii_params : ∃ τ : ℝ, 0 < τ ∧ τ ≤ 1 / 10 ∧ ∃ c, 0 < c ∧
    c < cNlp 1 ((1 + τ) ^ 2) (1 / 4) ∧
    ∃ U V : ℝ → ℝ, IsLVTravelingWave 1 ((1 + τ) ^ 2) (1 / 4) 2 c U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ := by
  obtain ⟨c₀, hc₀, hc₀2, U, V, hW, hn, -⟩ := cLLW_lt_two (d := 1) (r := 1) (a := 1 / 4) (b := 2)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨ρ, hρ, hnear⟩ := exists_lvWave_of_params_near (d := 1) (r := 1) (a := 1 / 4) (b := 2)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (show c₀ < (c₀ + 2) / 2 by linarith) ⟨U, V, hW, hn⟩
  set τ := min (1 / 10) (min (ρ / 3) ((2 - c₀) / 8)) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hτ1 : τ ≤ 1 / 10 := min_le_left _ _
  have hτρ : τ ≤ ρ / 3 := (min_le_right _ _).trans (min_le_left _ _)
  have hτc : τ ≤ (2 - c₀) / 8 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨U', V', hW', hn', -⟩ := hnear ((1 + τ) ^ 2) (1 / 4) 2
    (by rw [abs_lt]; constructor <;> nlinarith) (by simp [hρ]) (by simp [hρ])
  refine ⟨τ, hτ0, hτ1, (c₀ + 2) / 2, by linarith, ?_, U', V', hW', hn'⟩
  have hs : Real.sqrt ((1 + τ) ^ 2 * 1) = 1 + τ := by
    rw [mul_one, Real.sqrt_sq (by linarith)]
  unfold cNlp fSpeedInv
  rw [hs, sqrt_quarter]
  have e : 2 * (1 - 1 / 4 : ℝ) / (2 * (1 + τ) - 2 * (1 / 2)) = (3 / 2) / (1 + 2 * τ) := by
    congr 1 <;> ring
  rw [e]
  have key : 3 / 2 - 3 * τ ≤ (3 / 2) / (1 + 2 * τ) := by
    rw [le_div_iff₀ (by linarith)]; nlinarith
  linarith

/-- **Non-vacuity of Theorem 1.1(2)** (`thm1_1_ii`), with Theorem 1.2 (`thm1_2`) applied in the
same regime (`c₂ = sup S`, `c₁ = 2√(rd)`), where its conclusion `f(c₂) ≤ c₁` is informative. -/
theorem thm1_1_ii_thm1_2_nonvacuous : ∃ r : ℝ, 0 < r ∧ ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution 1 r (1 / 4) 2 tent tent u v ∧
    -- hypotheses of Theorem 1.1(2) that involve `r`
    2 < 2 * Real.sqrt (r * 1) ∧
    2 * Real.sqrt (r * 1) < 2 * (Real.sqrt (1 - 1 / 4) + Real.sqrt (1 / 4)) ∧
    (∃ c' < cNlp 1 r (1 / 4), ∃ U V : ℝ → ℝ, IsLVTravelingWave 1 r (1 / 4) 2 c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
    -- conclusion of Theorem 1.1(2)
    (cNlp 1 r (1 / 4) = Real.sqrt (r * 1) - Real.sqrt (1 / 4) +
        (1 - 1 / 4) / (Real.sqrt (r * 1) - Real.sqrt (1 / 4)) ∧
      cNlp 1 r (1 / 4) < 2 ∧
      (∀ ε, 0 < ε → ε < cNlp 1 r (1 / 4) → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x →
        x < (cNlp 1 r (1 / 4) - ε) * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < (2 * Real.sqrt (r * 1) - cNlp 1 r (1 / 4)) / 2 → ∀ η > (0 : ℝ),
        ∀ᶠ t in atTop, ∀ x, (cNlp 1 r (1 / 4) + ε) * t < x →
          x < (2 * Real.sqrt (r * 1) - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 * Real.sqrt (r * 1) + ε) * t < x →
        |u t x| + |v t x| ≤ η)) ∧
    -- Theorem 1.2 in the same regime: all its hypotheses, and its conclusion
    ∃ c₂ : ℝ, IsLUB {c : ℝ | 0 < c ∧ ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x ≤ c * t →
        |u t x - 1| + |v t x| ≤ η} c₂ ∧ c₂ ≤ 2 ∧
      (∀ c'' > c₂, ∃ c' < c'', ∃ U V : ℝ → ℝ, IsLVTravelingWave 1 r (1 / 4) 2 c' U V ∧
        ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ) ∧
      fSpeed (1 / 4) c₂ ≤ 2 * Real.sqrt (r * 1) := by
  obtain ⟨τ, hτ0, hτ1, c, hc0, hcN, U, V, hW, hn⟩ := thm1_1_ii_params
  obtain ⟨u, v, hsol, -⟩ := Internal.exists_isLVClassicalSolution (d := 1) (r := (1 + τ) ^ 2)
    (a := 1 / 4) (b := 2) one_pos (by positivity) (by norm_num) (by norm_num)
    tent_cont tent_cont tent_mem tent_mem
  have hs : Real.sqrt ((1 + τ) ^ 2 * 1) = 1 + τ := by
    rw [mul_one, Real.sqrt_sq (by linarith)]
  have hsq : (6 / 10 : ℝ) < Real.sqrt (1 - 1 / 4) := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hrd₁ : 2 < 2 * Real.sqrt ((1 + τ) ^ 2 * 1) := by rw [hs]; linarith
  have hrd₂ : 2 * Real.sqrt ((1 + τ) ^ 2 * 1) <
      2 * (Real.sqrt (1 - 1 / 4) + Real.sqrt (1 / 4)) := by
    rw [hs, sqrt_quarter]; linarith
  have hNP : ∃ c' < cNlp 1 ((1 + τ) ^ 2) (1 / 4), ∃ U V : ℝ → ℝ,
      IsLVTravelingWave 1 ((1 + τ) ^ 2) (1 / 4) 2 c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ :=
    ⟨c, hcN, U, V, hW, hn⟩
  have hT2 := GirardinLam.thm1_1_ii one_pos (by positivity)
    (by norm_num) (by norm_num) (by norm_num) tent_cont tent_mem tent_ne
    ⟨1, fun x hx => (tent_tsupport hx).2⟩ tent_cont tent_mem tent_ne tent_compact hsol
    hrd₁ hrd₂ hNP
  refine ⟨(1 + τ) ^ 2, by positivity, u, v, hsol, hrd₁, hrd₂, hNP, hT2, ?_⟩
  -- Theorem 1.2: `c₂ = sup S`
  obtain ⟨-, hN2, hlim1, -, -⟩ := hT2
  have hmem : ∀ s, 0 < s → s < cNlp 1 ((1 + τ) ^ 2) (1 / 4) → s ∈ spreadSet u v := by
    intro s hs0 hsN
    refine ⟨hs0, fun η hη => ?_⟩
    filter_upwards [hlim1 ((cNlp 1 ((1 + τ) ^ 2) (1 / 4) - s) / 2) (by linarith) (by linarith)
      η hη, eventually_gt_atTop 0] with t h ht x hx0 hx
    exact h x hx0 (lt_of_le_of_lt hx (mul_lt_mul_of_pos_right (by linarith) ht))
  obtain ⟨x₁, hx₁⟩ := u_le_exp (d := 1) (r := (1 + τ) ^ 2) (a := 1 / 4) (b := 2) one_pos
    (by positivity) (by norm_num) (by norm_num) tent_mem tent_mem hsol
    ⟨1, fun x hx => (tent_tsupport hx).2⟩
  have hup : ∀ s ∈ spreadSet u v, s ≤ 2 := by
    intro s hs
    by_contra hcon
    push Not at hcon
    have hlim : Tendsto (fun t : ℝ => exp (-((s - 2) * t - x₁))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (s - 2) * t - x₁) atTop atTop :=
        tendsto_atTop_add_const_right _ (-x₁) (tendsto_id.const_mul_atTop (by linarith))
      exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h1)
    obtain ⟨t, ht, hconv, hsmall⟩ := ((eventually_ge_atTop 1).and ((hs.2 (1 / 2)
      (by norm_num)).and (hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))).exists
    have h1 := hconv (s * t) (by have := hs.1; positivity) le_rfl
    have h2 := hx₁ t (by linarith) (s * t)
    have e : -(s * t - 2 * t - x₁) = -((s - 2) * t - x₁) := by ring
    rw [e] at h2
    have := neg_abs_le (u t (s * t) - 1)
    have := abs_nonneg (v t (s * t))
    linarith
  have hsS : (c + cNlp 1 ((1 + τ) ^ 2) (1 / 4)) / 2 ∈ spreadSet u v :=
    hmem _ (by linarith) (by linarith)
  have hne : (spreadSet u v).Nonempty := ⟨_, hsS⟩
  have hlub : IsLUB (spreadSet u v) (sSup (spreadSet u v)) := isLUB_csSup hne ⟨2, hup⟩
  have hc₂2 : sSup (spreadSet u v) ≤ 2 := csSup_le hne hup
  have hcc₂ : c < sSup (spreadSet u v) := lt_of_lt_of_le (by linarith) (hlub.1 hsS)
  have hc₂ : ∀ c'' > sSup (spreadSet u v), ∃ c' < c'', ∃ U V : ℝ → ℝ,
      IsLVTravelingWave 1 ((1 + τ) ^ 2) (1 / 4) 2 c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ :=
    fun c'' hc'' => ⟨c, by linarith, U, V, hW, hn⟩
  refine ⟨sSup (spreadSet u v), hlub, hc₂2, hc₂, ?_⟩
  have hv0 : ∀ x, v 0 x = tent x := fun x => (hsol.2.2.2.2.2.1 x).2
  exact GirardinLam.thm1_2 one_pos (by positivity) (by norm_num)
    (by norm_num) (by norm_num) le_rfl (by linarith) hc₂ tent_cont tent_mem tent_cont tent_mem
    hsol hlub (Or.inl ⟨_, fun x => by rw [hv0]; exact tent_exp_bdd _ x⟩)

/-- **Non-vacuity of Theorem 1.1(3)** (`thm1_1_iii`): `d = 1`, `r = 4`, `a = 1/4`, `b = 2`
(`2√(rd) = 4 ≥ 2(√(3/4) + 1/2)`), tent data; both premises inside the conclusion are met
(`c₀ = 1/2` with `c₁ = 1 ≤ 2√(3/4)`; `c₀ = 2` above the wave speed `< 2` of `cLLW_lt_two`). -/
theorem thm1_1_iii_nonvacuous : ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution 1 4 (1 / 4) 2 tent tent u v ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < 1 / 2 * t → |u t x - 1| + |v t x| ≤ η) ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 2 * t < x → x < 3 * t → |u t x| + |v t x - 1| ≤ η) ∧
    (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 5 * t < x → |u t x| + |v t x| ≤ η) := by
  obtain ⟨u, v, hsol, -⟩ := Internal.exists_isLVClassicalSolution (d := 1) (r := 4)
    (a := 1 / 4) (b := 2) one_pos (by norm_num) (by norm_num) (by norm_num)
    tent_cont tent_cont tent_mem tent_mem
  have hs : Real.sqrt (4 * 1 : ℝ) = 2 := by
    rw [show (4 * 1 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq1 : Real.sqrt (1 - 1 / 4 : ℝ) ≤ 1 := Real.sqrt_le_one.mpr (by norm_num)
  have hsq2 : (1 / 2 : ℝ) ≤ Real.sqrt (1 - 1 / 4) := Real.le_sqrt_of_sq_le (by norm_num)
  obtain ⟨h1, h2, h3⟩ := GirardinLam.thm1_1_iii one_pos
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) tent_cont tent_mem tent_ne
    ⟨1, fun x hx => (tent_tsupport hx).2⟩ tent_cont tent_mem tent_ne tent_compact hsol
    (by rw [hs]; norm_num) (Or.inl (by rw [hs, sqrt_quarter]; linarith))
  obtain ⟨c, hc0, hc2, U, V, hW, hn, -⟩ := cLLW_lt_two (d := 1) (r := 4) (a := 1 / 4) (b := 2)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨u, v, hsol, h1 (1 / 2) (by norm_num) ⟨1, by norm_num, fun c' U V hW hn => ?_⟩, ?_, ?_⟩
  · have := Competition.Internal.Wave.lvWave_two_mul_sqrt_le (by norm_num) (by norm_num)
      (by norm_num) hW hn
    linarith
  · intro η hη
    filter_upwards [h2 2 ⟨c, hc2, U, V, hW, hn⟩ 1 one_pos η hη] with t h x hx1 hx2
    exact h x hx1 (by rw [hs]; linarith)
  · intro η hη
    filter_upwards [h3 1 one_pos η hη] with t h x hx
    exact h x (by rw [hs]; linarith)

/-- **Non-vacuity of Theorem 1.3** (`thm1_3`): `d = 1`, `r = 1/4` (`2√(rd) = 1`), `a = 1/4`,
`b = 2`, `c₂ = 2`, `c₁ = 3` (`f(2) = 2 < 3`; a wave of speed `< 2` by `cLLW_lt_two`). A classical
solution with the data given by the theorem exists, so the universally quantified conclusion is
not vacuous. -/
theorem thm1_3_nonvacuous : ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
    ∃ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution 1 (1 / 4) (1 / 4) 2 u₀ v₀ u v ∧
      (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < 1 * t → |u t x - 1| + |v t x| ≤ η) ∧
      (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + 1 / 4) * t < x → x < (3 - 1 / 4) * t →
        |u t x| + |v t x - 1| ≤ η) ∧
      (∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (3 + 1) * t < x → |u t x| + |v t x| ≤ η) := by
  have hs : Real.sqrt ((1 / 4 : ℝ) * 1) = 1 / 2 := by rw [mul_one, sqrt_quarter]
  obtain ⟨c, hc0, hc2, U, V, hW, hn, -⟩ := cLLW_lt_two (d := 1) (r := 1 / 4) (a := 1 / 4)
    (b := 2) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hf : fSpeed (1 / 4) 2 < 3 := by
    unfold fSpeed
    rw [sqrt_quarter, show (2 : ℝ) ^ 2 - 4 * (1 - 1 / 4) = 1 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  obtain ⟨u₀, v₀, hu₀, hv₀, hI, hu₀ne, hv₀ne, hall⟩ :=
    GirardinLam.thm1_3 (d := 1) (r := 1 / 4) (a := 1 / 4) (b := 2)
      (c₁ := 3) (c₂ := 2) one_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by rw [hs]; norm_num) (by norm_num) ⟨c, hc2, U, V, hW, hn⟩ hf
  obtain ⟨u, v, hsol, -⟩ := Internal.exists_isLVClassicalSolution (d := 1) (r := 1 / 4)
    (a := 1 / 4) (b := 2) one_pos (by norm_num) (by norm_num) (by norm_num)
    hu₀ hv₀ (fun x => (hI x).1) (fun x => (hI x).2)
  obtain ⟨h1, h2, h3⟩ := hall u v hsol
  refine ⟨u₀, v₀, hu₀, hv₀, hu₀ne, hv₀ne, u, v, hsol, fun η hη => ?_,
    fun η hη => ?_, h3 1 one_pos⟩
  · filter_upwards [h1 1 one_pos (by norm_num) η hη] with t h x hx
    exact h x (by linarith)
  · exact h2 (1 / 4) (by norm_num) (by norm_num) η hη

/-- **Non-vacuity of Theorem 1.1(1)** (`thm1_1_i`): concrete parameters `d = r = 1/4`, `a = 1/2`,
`b = 2`, tent data, and the classical solution given by `exists_isLVClassicalSolution`;
`GirardinLam.thm1_1_i` applies and yields its (nontrivial) conclusion. -/
theorem thm1_1_i_nonvacuous : ∃ u v : ℝ → ℝ → ℝ,
    IsLVClassicalSolution (1/4) (1/4) (1/2) 2 tent tent u v ∧
    ((∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → |v t x| ≤ η) ∧
      (∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
        |u t x - 1| ≤ η) ∧
      (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (2 + ε) * t < x → |u t x| ≤ η)) := by
  obtain ⟨u, v, hsol, -⟩ := Internal.exists_isLVClassicalSolution (d := 1/4) (r := 1/4)
    (a := 1/2) (b := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    tent_cont tent_cont tent_mem tent_mem
  have hrd : 2 * Real.sqrt ((1/4 : ℝ) * (1/4)) < 2 := by
    rw [show (1/4 : ℝ) * (1/4) = (1/4)^2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  exact ⟨u, v, hsol, GirardinLam.thm1_1_i (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) tent_cont tent_mem tent_ne
    ⟨1, fun x hx => (tent_tsupport hx).2⟩
    tent_cont tent_mem tent_ne tent_compact hsol hrd⟩

end GirardinLam.NonVacuity

end
