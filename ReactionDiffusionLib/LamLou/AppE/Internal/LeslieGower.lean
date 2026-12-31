/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppE.IsCompetitionSystem
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Non-vacuity of (H1)–(H4): the discrete Leslie–Gower competition map

The map `S(x, y) = (2x / (1 + x + y/2), 2y / (1 + x/2 + y))` on `X₁ = X₂ = ℝ` with
`P_i = C_i = [0, ∞)` satisfies `IsCompetitionSystem` (Lam–Lou, Section E.1, (H1)–(H4)) with
`E₁ = (1, 0)` and `E₂ = (0, 1)`. On each axis it is the Beverton–Holt map `x ↦ 2x / (1 + x)`,
whose iterates are explicit: `2ⁿ x / ((2ⁿ - 1) x + 1)`.

## Main results

* `ReactionDiffusionLib.LamLou.leslieGower_isCompetitionSystem`
-/

@[expose] public section

namespace ReactionDiffusionLib.LamLou

open Filter Set Topology

/-- The discrete Leslie–Gower map `(x, y) ↦ (2x / (1 + x + y/2), 2y / (1 + x/2 + y))`. -/
noncomputable def leslieGower (p : ℝ × ℝ) : ℝ × ℝ :=
  (2 * p.1 / (1 + p.1 + p.2 / 2), 2 * p.2 / (1 + p.1 / 2 + p.2))

/-- The half-line `[0, ∞)` is a solid cone in `ℝ`. -/
theorem isSolidCone_Ici_zero : IsSolidCone (Ici (0 : ℝ)) := by
  refine ⟨⟨⟨isClosed_Ici, convex_Ici 0⟩, ?_, ?_⟩, ?_⟩
  · rintro μ hμ _ ⟨x, hx, rfl⟩
    exact mul_nonneg hμ hx
  · ext x
    simp only [mem_inter_iff, mem_Ici, Set.mem_neg, mem_singleton_iff]
    constructor
    · rintro ⟨h1, h2⟩
      linarith
    · rintro rfl
      simp
  · rw [interior_Ici]
    exact ⟨1, one_pos⟩

private theorem den_pos {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 < 1 + u + v / 2 := by
  positivity

private theorem den_pos' {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 < 1 + u / 2 + v := by
  positivity

/-- The iterates of `S` on the first axis. -/
private theorem iterate_fst (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    leslieGower^[n] (x, 0) = (2 ^ n * x / ((2 ^ n - 1) * x + 1), 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hD : 0 < (2 ^ n - 1) * x + 1 := by nlinarith
    have hD' : 0 < (2 ^ (n + 1) - 1) * x + 1 := by
      have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    simp only [leslieGower, zero_div, add_zero, mul_zero, Prod.mk.injEq, and_true]
    have hE : 0 < 1 + 2 ^ n * x / ((2 ^ n - 1) * x + 1) := by positivity
    rw [div_eq_div_iff hE.ne' hD'.ne']
    field_simp
    ring

/-- The iterates of `S` on the second axis. -/
private theorem iterate_snd (x : ℝ) (hx : 0 ≤ x) (n : ℕ) :
    leslieGower^[n] (0, x) = (0, 2 ^ n * x / ((2 ^ n - 1) * x + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have hD : 0 < (2 ^ n - 1) * x + 1 := by nlinarith
    have hD' : 0 < (2 ^ (n + 1) - 1) * x + 1 := by
      have : (1 : ℝ) ≤ 2 ^ (n + 1) := one_le_pow₀ (by norm_num)
      nlinarith
    simp only [leslieGower, zero_div, add_zero, mul_zero, Prod.mk.injEq, true_and]
    have hE : 0 < 1 + 2 ^ n * x / ((2 ^ n - 1) * x + 1) := by positivity
    rw [div_eq_div_iff hE.ne' hD'.ne']
    field_simp
    ring

/-- The Beverton–Holt iterates converge to `1` from every `x > 0`. -/
private theorem tendsto_bevertonHolt (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => 2 ^ n * x / ((2 ^ n - 1) * x + 1)) atTop (𝓝 1) := by
  have hq : Tendsto (fun n : ℕ => ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hlim : Tendsto (fun n : ℕ => x / ((1 - ((1 : ℝ) / 2) ^ n) * x + ((1 : ℝ) / 2) ^ n))
      atTop (𝓝 (x / ((1 - 0) * x + 0))) :=
    tendsto_const_nhds.div (((tendsto_const_nhds.sub hq).mul tendsto_const_nhds).add hq)
      (by simp [hx.ne'])
  rw [show x / ((1 - 0) * x + 0) = 1 by simp [hx.ne']] at hlim
  refine hlim.congr fun n => ?_
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_pow, one_pow]
  field_simp

/-- The iterates of `x ↦ 2x`. -/
private theorem iterate_double (n : ℕ) (x : ℝ) : (fun x : ℝ => 2 * x)^[n] x = 2 ^ n * x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    ring

private theorem enorm_two_pow_mul (n : ℕ) (x : ℝ) :
    ‖(2 : ℝ) ^ n * x‖ₑ = ENNReal.ofReal (2 ^ n * |x|) := by
  rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_pow, abs_two]

private theorem two_pow_eq_ofReal (n : ℕ) : (2 : ENNReal) ^ n = ENNReal.ofReal (2 ^ n) := by
  rw [ENNReal.ofReal_pow (by norm_num)]
  simp

/-- `r̃_{[0,∞)}(x ↦ 2x) = 2`. -/
theorem bonsallConeSpectralRadius_double :
    bonsallConeSpectralRadius (Ici (0 : ℝ)) (fun x => 2 * x) = 2 := by
  have hsup : ∀ n : ℕ, (⨆ x ∈ Ici (0 : ℝ), ⨆ (_ : ‖x‖ ≤ 1),
      ‖(fun x : ℝ => 2 * x)^[n] x‖ₑ) = 2 ^ n := by
    intro n
    apply le_antisymm
    · refine iSup₂_le fun x _ => iSup_le fun hx => ?_
      rw [iterate_double, enorm_two_pow_mul, two_pow_eq_ofReal]
      rw [Real.norm_eq_abs] at hx
      exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (by positivity) hx)
    · refine le_iSup₂_of_le (1 : ℝ) (mem_Ici.2 zero_le_one) (le_iSup_of_le (by simp) ?_)
      rw [iterate_double, enorm_two_pow_mul, two_pow_eq_ofReal, abs_one, mul_one]
  unfold bonsallConeSpectralRadius
  simp_rw [hsup]
  rw [Filter.limsup_congr (eventually_atTop.2 ⟨1, fun n hn =>
    ENNReal.pow_rpow_inv_natCast (by omega) 2⟩), limsup_const]

/-- The linear part `f_i(x) = 2x` satisfies the conditions of (H2). -/
private theorem double_props :
    MapsTo (fun x : ℝ => 2 * x) (Ici 0) (Ici 0) ∧
      IsCompactMapOn (Ici (0 : ℝ)) (fun x => 2 * x) ∧
      (∀ x ∈ Ici (0 : ℝ), ∀ t : ℝ, 0 ≤ t → 2 * (t • x) = t • (2 * x)) ∧
      (∀ x ∈ Ici (0 : ℝ), ∀ y ∈ Ici (0 : ℝ), y - x ∈ Ici 0 \ {0} →
        2 * y - 2 * x ∈ interior (Ici 0)) ∧
      1 < bonsallConeSpectralRadius (Ici (0 : ℝ)) (fun x => 2 * x) := by
  refine ⟨fun x hx => mul_nonneg zero_le_two hx, ?_, ?_, ?_, ?_⟩
  · intro B _ hB
    obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.1 hB
    refine Metric.isCompact_of_isClosed_isBounded isClosed_closure
      (Bornology.IsBounded.closure (isBounded_iff_forall_norm_le.2 ⟨2 * r, ?_⟩))
    rintro _ ⟨x, hx, rfl⟩
    rw [norm_mul, Real.norm_two]
    exact mul_le_mul_of_nonneg_left (hr x hx) zero_le_two
  · intro x _ t _
    simp only [smul_eq_mul]
    ring
  · rintro x - y - ⟨hxy, hne⟩
    simp only [mem_Ici, sub_nonneg, mem_singleton_iff, sub_eq_zero] at hxy hne
    rw [interior_Ici, mem_Ioi]
    linarith [lt_of_le_of_ne hxy (Ne.symm hne)]
  · rw [bonsallConeSpectralRadius_double]
    norm_num

/-- The remainder `η(x) = S(x) - (2x₁, 2x₂)` of (H2) is `o(‖x‖)` at `0` within the cone. -/
private theorem tendsto_remainder :
    Tendsto (fun x : ℝ × ℝ => ‖leslieGower x - (2 * x.1, 2 * x.2)‖ / ‖x‖)
      (𝓝[Ici (0 : ℝ) ×ˢ Ici 0 \ {0}] 0) (𝓝 0) := by
  have h0 : Tendsto (fun x : ℝ × ℝ => 3 * ‖x‖) (𝓝[Ici (0 : ℝ) ×ˢ Ici 0 \ {0}] 0) (𝓝 0) := by
    have := (tendsto_norm_zero (E := ℝ × ℝ)).const_mul 3
    rw [mul_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun x => by positivity) ?_ h0
  filter_upwards [self_mem_nhdsWithin] with p hp
  obtain ⟨⟨hp1, hp2⟩, -⟩ := hp
  simp only [mem_Ici] at hp1 hp2
  have n1 := norm_fst_le p
  have n2 := norm_snd_le p
  rw [Real.norm_eq_abs, abs_of_nonneg hp1] at n1
  rw [Real.norm_eq_abs, abs_of_nonneg hp2] at n2
  have k1 := mul_le_mul n1 n1 hp1 (norm_nonneg p)
  have k2 := mul_le_mul n1 n2 hp2 (norm_nonneg p)
  have k3 := mul_le_mul n2 n1 hp1 (norm_nonneg p)
  have k4 := mul_le_mul n2 n2 hp2 (norm_nonneg p)
  have D := den_pos hp1 hp2
  have E := den_pos' hp1 hp2
  refine div_le_of_le_mul₀ (norm_nonneg _) (by positivity) ?_
  rw [norm_prod_le_iff]
  simp only [leslieGower, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  constructor
  · rw [show 2 * p.1 / (1 + p.1 + p.2 / 2) - 2 * p.1
        = -(2 * p.1 * (p.1 + p.2 / 2) / (1 + p.1 + p.2 / 2)) by field_simp; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 * p.1 * (p.1 + p.2 / 2) := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by nlinarith
  · rw [show 2 * p.2 / (1 + p.1 / 2 + p.2) - 2 * p.2
        = -(2 * p.2 * (p.1 / 2 + p.2) / (1 + p.1 / 2 + p.2)) by field_simp; ring,
      abs_neg, abs_of_nonneg (by positivity)]
    calc _ ≤ 2 * p.2 * (p.1 / 2 + p.2) := div_le_self (by positivity) (by linarith)
      _ ≤ _ := by nlinarith

/-- **Non-vacuity of (H1)–(H4).** The Leslie–Gower map with `P_i = C_i = [0, ∞) ⊂ ℝ` is a
competition system in the sense of Lam–Lou, Section E.1, with `x̂₁ = x̂₂ = 1`. -/
theorem leslieGower_isCompetitionSystem :
    IsCompetitionSystem (Ici (0 : ℝ)) (Ici (0 : ℝ)) (Ici (0 : ℝ)) (Ici (0 : ℝ)) leslieGower 1 1
    where
  solid_P₁ := isSolidCone_Ici_zero
  solid_P₂ := isSolidCone_Ici_zero
  solid_C₁ := isSolidCone_Ici_zero
  solid_C₂ := isSolidCone_Ici_zero
  C₁_subset := subset_rfl
  C₂_subset := subset_rfl
  mapsTo := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [mem_Ici] at hu hv
    exact ⟨div_nonneg (by positivity) (den_pos hu hv).le,
      div_nonneg (by positivity) (den_pos' hu hv).le⟩
  continuousOn := by
    refine ContinuousOn.prodMk ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
      exact (den_pos hp.1 hp.2).ne'
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_
      exact (den_pos' hp.1 hp.2).ne'
  h1_orderCompact := by
    intro x _
    refine ((isCompact_Icc (a := (0 : ℝ)) (b := 2)).prod
      (isCompact_Icc (a := (0 : ℝ)) (b := 2))).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc))
    rintro _ ⟨⟨u, v⟩, ⟨⟨hu, hv⟩, -⟩, rfl⟩
    simp only [mem_Ici] at hu hv
    refine ⟨⟨div_nonneg (by positivity) (den_pos hu hv).le, ?_⟩,
      ⟨div_nonneg (by positivity) (den_pos' hu hv).le, ?_⟩⟩
    · change 2 * u / (1 + u + v / 2) ≤ 2
      rw [div_le_iff₀ (den_pos hu hv)]
      nlinarith
    · change 2 * v / (1 + u / 2 + v) ≤ 2
      rw [div_le_iff₀ (den_pos' hu hv)]
      nlinarith
  h1_strictMono := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ⟨⟨h1, h2⟩, hne⟩
    simp only [mem_Ici, Prod.fst_sub, Prod.snd_sub, Set.mem_neg, neg_sub, sub_nonneg] at *
    simp only [mem_singleton_iff, Prod.ext_iff, sub_eq_zero, not_and] at hne
    have Dx := den_pos hx₁ hx₂
    have Dy := den_pos hy₁ hy₂
    have Ex := den_pos' hx₁ hx₂
    have Ey := den_pos' hy₁ hy₂
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [leslieGower, Prod.fst_sub, mem_Ici, sub_nonneg]
      rw [div_le_div_iff₀ Dx Dy]
      nlinarith [mul_le_mul h1 h2 hy₂ hy₁]
    · simp only [leslieGower, Prod.snd_sub, Set.mem_neg, mem_Ici, neg_sub, sub_nonneg]
      rw [div_le_div_iff₀ Ey Ex]
      nlinarith [mul_le_mul h1 h2 hy₂ hy₁]
    · simp only [mem_singleton_iff, Prod.ext_iff, leslieGower, sub_eq_zero, not_and]
      intro hS1
      rcases h1.lt_or_eq with h1 | h1
      · exfalso
        rw [div_eq_div_iff Dy.ne' Dx.ne'] at hS1
        nlinarith [mul_le_mul h1.le h2 hy₂ hy₁]
      · have h2' : y₂ < x₂ := lt_of_le_of_ne h2 fun h => hne h1.symm h
        intro hS2
        rw [div_eq_div_iff Ey.ne' Ex.ne'] at hS2
        subst h1
        nlinarith [mul_le_mul_of_nonneg_left h2'.le hx₁]
  h2 := ⟨fun x => 2 * x, fun x => 2 * x, double_props, double_props, tendsto_remainder⟩
  h3_mapsTo₁ := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [mem_singleton_iff] at hv
    subst hv
    simp only [mem_Ici] at hu
    refine ⟨div_nonneg (by positivity) (den_pos hu le_rfl).le, ?_⟩
    simp [leslieGower]
  h3_mem₁ := by
    rw [interior_Ici]
    exact one_pos
  h3_fixed₁ := by
    norm_num [leslieGower]
  h3_tendsto₁ := by
    rintro x ⟨hx, hx0⟩
    simp only [mem_Ici, mem_singleton_iff] at hx hx0
    simp_rw [iterate_fst x hx]
    exact (tendsto_bevertonHolt x (lt_of_le_of_ne hx (Ne.symm hx0))).prodMk_nhds
      tendsto_const_nhds
  h3_mapsTo₂ := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    simp only [mem_singleton_iff] at hu
    subst hu
    simp only [mem_Ici] at hv
    refine ⟨by simp [leslieGower], div_nonneg (by positivity) (den_pos' le_rfl hv).le⟩
  h3_mem₂ := by
    rw [interior_Ici]
    exact one_pos
  h3_fixed₂ := by
    norm_num [leslieGower]
  h3_tendsto₂ := by
    rintro x ⟨hx, hx0⟩
    simp only [mem_Ici, mem_singleton_iff] at hx hx0
    simp_rw [iterate_snd x hx]
    exact tendsto_const_nhds.prodMk_nhds
      (tendsto_bevertonHolt x (lt_of_le_of_ne hx (Ne.symm hx0)))
  h4_strong := by
    rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩ ⟨y₁, y₂⟩ ⟨hy₁, hy₂⟩ ⟨⟨h1, h2⟩, hne⟩ hint
    simp only [mem_Ici, Prod.fst_sub, Prod.snd_sub, Set.mem_neg, neg_sub, sub_nonneg] at *
    simp only [mem_singleton_iff, Prod.ext_iff, sub_eq_zero, not_and] at hne
    rw [interior_prod_eq, interior_Ici] at hint
    simp only [mem_prod, mem_Ioi] at hint
    have Dx := den_pos hx₁ hx₂
    have Dy := den_pos hy₁ hy₂
    have Ex := den_pos' hx₁ hx₂
    have Ey := den_pos' hy₁ hy₂
    refine interior_maximal (t := Ioi 0 ×ˢ Iio 0) ?_ (isOpen_Ioi.prod isOpen_Iio) ⟨?_, ?_⟩
    · rintro p ⟨hp1, hp2⟩
      exact ⟨le_of_lt hp1, by simpa using hp2.le⟩
    · simp only [leslieGower, Prod.fst_sub, mem_Ioi, sub_pos]
      rw [div_lt_div_iff₀ Dx Dy]
      rcases h1.lt_or_eq with h1 | h1
      · nlinarith [mul_le_mul h1.le h2 hy₂ hy₁]
      · have h2' : y₂ < x₂ := lt_of_le_of_ne h2 fun h => hne h1.symm h
        subst h1
        have : 0 < x₁ := by rcases hint with h | h <;> exact h.1
        nlinarith [mul_lt_mul_of_pos_left h2' this]
    · simp only [leslieGower, Prod.snd_sub, mem_Iio, sub_neg]
      rw [div_lt_div_iff₀ Ey Ex]
      rcases h2.lt_or_eq with h2 | h2
      · nlinarith [mul_le_mul h1 h2.le hy₂ hy₁]
      · have h1' : x₁ < y₁ := lt_of_le_of_ne h1 fun h => hne h.symm h2
        subst h2
        have : 0 < y₂ := by rcases hint with h | h <;> exact h.2
        nlinarith [mul_lt_mul_of_pos_left h1' this]
  h4_interior := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩ hu0 hv0
    simp only [mem_Ici] at hu hv
    rw [interior_prod_eq, interior_Ici]
    have hu' : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
    have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
    exact ⟨div_pos (by positivity) (den_pos hu hv), div_pos (by positivity) (den_pos' hu hv)⟩

end ReactionDiffusionLib.LamLou

end
