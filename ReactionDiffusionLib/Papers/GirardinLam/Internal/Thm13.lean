/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.TerraceSub
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LambdaU
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import ReactionDiffusionLib.Papers.GirardinLam.LambdaV
public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import Mathlib.Order.Filter.AtTopBot.Basic
import ReactionDiffusionLib.Papers.GirardinLam.Internal.UpperLimitBarrier
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VInvasionTail
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVLeftLimit
import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Thm12Core
import ReactionDiffusionLib.Papers.GirardinLam.Internal.FSpeedFacts
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# Theorem 1.3: generalized terraces

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Theorem 1.3 and Proposition 1.6 (§4.3).

Data (`terraceData`): `u₀ = u̲(0, ·)`, the sub-solution of `TerraceSub` at `t = 0` (the
`(1 − a)`-wave `χ` at speed `c₂` glued to `w̲ = e^{−Λy} − Ke^{−(Λ+η)y}`, `Λ = Λ(c₂, c₁)`), and
`v₀ = min(1, e^{−λ_v(c₁)x})`. For every bounded classical solution with these data:
* `u ≥ u̲` (`lvClassical_ge_terraceSub`), so `u ≥ (1 − a)/2` on `x ≤ (c₂ − ε)t`, and
  `(u, v) → (1, 0)` there (`tendsto_one_zero_of_left_lower`);
* `u ≤ e^{Λx₀}e^{−Λ(x − (Λ + 1/Λ)t)}` (KPP barrier; `Λ + 1/Λ < c₁` is Lemma 3.2) and
  `v ≤ e^{−λ_v(c₁)(x − c₁t)}`, which give the third limit;
* `v` invades up to `c₁` (`v_invasion_tail`) and the `F_δ` super-pair gives `u → 0` behind it
  (`upperLimit_of_barrier`, with `λ(c)(c₁ − c) < λ(c₂)(c₁ − c₂) = Λ(c₁ − (Λ² + 1)/Λ)` for
  `c > c₂`): the second limit.
Our route differs from the paper's: the super-solution of Proposition 1.6 is not constructed;
Proposition 1.6 items 1–3 (ordering of the initial data between super- and sub-solution) are not
needed since the data are chosen as the sub-solution itself.

## Main statements

* `GirardinLam.Internal.thm1_3_core`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition

theorem terraceSub_nonneg (a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ) (q : ℝ × ℝ) :
    0 ≤ terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ q := by
  simp only [terraceSub]; split_ifs
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact le_max_left _ _

theorem terraceSub_le_one {a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ} (ha : 0 ≤ a) (hlm : 0 < lm)
    (hk : lm ^ 2 < 1 - a) (hρ : 0 ≤ ρ) (hη : 0 < η) (hηΛ : η ≤ Λ) (hK1 : 1 ≤ K) (q : ℝ × ℝ) :
    terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ q ≤ 1 := by
  obtain ⟨-, -, hrng, -⟩ := hatChi_facts hlm hk
  have hW1 : max 0 (terraceW c₁ ρ Λ η K P q) ≤ 1 :=
    max_le zero_le_one (terraceW_le_one hρ hη hηΛ hK1 q)
  simp only [terraceSub]
  split_ifs
  · exact max_le (by linarith [(hrng (q.2 - c₂ * suTau 0 q - Q)).2]) hW1
  · exact hW1

/-- The initial datum lies below `e^{Λ(P + y₁)}e^{−Λx}`. -/
theorem terraceSub_init_le {a lm c₂ c₁ ρ Λ η K P Q y₁ : ℝ} (ha : 0 ≤ a) (hlm : 0 < lm)
    (hk : lm ^ 2 < 1 - a) (hρ : 0 ≤ ρ) (hη : 0 < η) (hηΛ : η ≤ Λ) (hK1 : 1 ≤ K) (hy₁ : 0 ≤ y₁)
    (x : ℝ) :
    terraceSub a lm c₂ c₁ ρ Λ η K P Q y₁ (0, x) ≤ exp (Λ * (P + y₁)) * exp (-(Λ * x)) := by
  have hΛ : 0 ≤ Λ := hη.le.trans hηΛ
  have hτ : suTau 0 ((0 : ℝ), x) = 0 := by simp [suTau]
  by_cases hx : x - P ≤ y₁
  · refine (terraceSub_le_one ha hlm hk hρ hη hηΛ hK1 _).trans ?_
    rw [← exp_add]
    exact one_le_exp (by nlinarith)
  · push Not at hx
    have hy : ¬ suY c₁ 0 P ((0 : ℝ), x) ≤ y₁ := by
      simp only [suY, hτ, mul_zero, sub_zero]; linarith
    simp only [terraceSub, hy, ↓reduceIte]
    refine max_le (by positivity) ?_
    unfold terraceW expG
    simp only [hτ, mul_zero, sub_zero, neg_zero, exp_zero, one_mul]
    have h1 : 0 ≤ K * exp (-((Λ + η) * (x - P))) := by positivity
    have h2 : exp (-(Λ * (x - P))) ≤ exp (Λ * (P + y₁)) * exp (-(Λ * x)) := by
      rw [← exp_add]; exact exp_le_exp.2 (by nlinarith)
    linarith

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- The parameters of Theorem 1.3. -/
theorem exists_terrace_params (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    {c₁ c₂ : ℝ} (hc₂a : 2 * Real.sqrt (1 - a) < c₂) (hc₂₁ : c₂ < c₁)
    (hf : fSpeed a c₂ < c₁) :
    ∃ lm Λ η K y₁ D₀ : ℝ, 0 < lm ∧ lm ^ 2 < 1 - a ∧ lm = lambdaU a c₂ ∧
      hatSpeed (1 - a) lm = c₂ ∧ Λ ^ 2 - c₁ * Λ + lm * (c₁ - c₂) + 1 = 0 ∧ 0 < Λ ∧
      lm < Λ ∧ Λ + 1 / Λ < c₁ ∧ 0 < η ∧ η ≤ Λ ∧ η ≤ lambdaV d r c₁ ∧ 1 ≤ K ∧
      1 + a ≤ K * (η * (c₁ - 2 * Λ - η)) ∧ Real.log K / η < y₁ ∧ 0 ≤ y₁ ∧
      TerraceInterface a lm c₂ c₁ (lm * (c₁ - c₂)) Λ η K 0 (-D₀) y₁ := by
  have hsa : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hc₂0 : 0 < c₂ := by linarith
  set lm := lambdaU a c₂ with hlm
  have hc4 : 4 * (1 - a) < c₂ ^ 2 := by
    have : (2 * Real.sqrt (1 - a)) ^ 2 = 4 * (1 - a) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]; norm_num
    nlinarith
  have hchar : lm ^ 2 - c₂ * lm + (1 - a) = 0 := lambdaU_char hc4.le
  have hlm0 : 0 < lm := lambdaU_pos ha₁ hc₂0
  have hlmsq : lm ^ 2 < 1 - a := by
    have hs := Real.sqrt_pos.2 (show 0 < c₂ ^ 2 - 4 * (1 - a) by linarith)
    have e : c₂ - 2 * lm = Real.sqrt (c₂ ^ 2 - 4 * (1 - a)) := by rw [hlm, lambdaU]; ring
    have : 0 < lm * (c₂ - 2 * lm) := mul_pos hlm0 (by linarith)
    nlinarith
  have hspeed : hatSpeed (1 - a) lm = c₂ := by
    unfold hatSpeed; field_simp; linarith
  -- `Λ`
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha₀.le
  have hR : 0 < capRadicand a c₂ c₁ := by
    refine (capRadicand_pos_iff ha₀.le hc4.le ?_).2 hf
    have : 0 < Real.sqrt a := Real.sqrt_pos.2 ha₀
    linarith
  set Λ := capLambda a c₂ c₁ with hΛ
  have hΛchar : Λ ^ 2 - c₁ * Λ + lm * (c₁ - c₂) + 1 = 0 := capLambda_char hR.le
  have hΛ0 : 0 < Λ := capLambda_pos ha₁ hc₂0 hc₂₁.le
  have hgapΛ : c₁ - 2 * Λ = Real.sqrt (capRadicand a c₂ c₁) := by
    rw [hΛ, capLambda]; ring
  have hgap0 : 0 < c₁ - 2 * Λ := by rw [hgapΛ]; exact Real.sqrt_pos.2 hR
  have hlmΛ : lm < Λ := by
    have hlmh := lambdaU_le_half a c₂
    rw [← hlm] at hlmh
    have h1 : Real.sqrt (capRadicand a c₂ c₁) < c₁ - 2 * lm := by
      rw [Real.sqrt_lt' (by linarith)]
      have hdef : capRadicand a c₂ c₁ = c₁ ^ 2 - 4 * (lm * (c₁ - c₂) + 1) := rfl
      rw [hdef]
      nlinarith
    linarith
  have hσΛ : Λ + 1 / Λ < c₁ := by
    have := capLambda_sq_add_one_div_lt ha₀.le ha₁ hc₂a.le hc₂₁ hf.le
    rw [← hΛ] at this
    have e : Λ + 1 / Λ = (Λ ^ 2 + 1) / Λ := by field_simp
    rw [e]; exact this
  -- `η`, `K`, `y₁`
  have hc₁0 : 0 < c₁ := by linarith
  have hlv0 : 0 < lambdaV d r c₁ := lambdaV_pos hd hr hc₁0
  set η := min (min Λ (lambdaV d r c₁)) ((c₁ - 2 * Λ) / 2) with hη
  have hη0 : 0 < η := lt_min (lt_min hΛ0 hlv0) (by linarith)
  have hηΛ : η ≤ Λ := (min_le_left _ _).trans (min_le_left _ _)
  have hηv : η ≤ lambdaV d r c₁ := (min_le_left _ _).trans (min_le_right _ _)
  have hηg : η ≤ (c₁ - 2 * Λ) / 2 := min_le_right _ _
  have hκ : 0 < η * (c₁ - 2 * Λ - η) := mul_pos hη0 (by linarith)
  set K := max 1 ((1 + a) / (η * (c₁ - 2 * Λ - η))) with hK
  have hK1 : 1 ≤ K := le_max_left _ _
  have hKa : 1 + a ≤ K * (η * (c₁ - 2 * Λ - η)) := by
    have := le_max_right 1 ((1 + a) / (η * (c₁ - 2 * Λ - η)))
    rwa [div_le_iff₀ hκ] at this
  set y₁ := Real.log K / η + 1 with hy₁
  have hlogK : 0 ≤ Real.log K / η := div_nonneg (Real.log_nonneg hK1) hη0.le
  have hgy : 0 < expG Λ η K y₁ := expG_pos hη0 (by rw [hy₁]; linarith) (by linarith)
  -- the shift `D₀`
  obtain ⟨-, -, -, -, -, -, k₁, K₁, ξ₀, -, hK₁, htail⟩ := hatChi_facts hlm0 hlmsq
  obtain ⟨D₀, hD1, hD2⟩ := ((eventually_ge_atTop (ξ₀ - y₁)).and
    (eventually_mul_exp_le (A := K₁) (B := y₁) hlm0 (show 0 < expG Λ η K y₁ / 2 by
      positivity))).exists
  refine ⟨lm, Λ, η, K, y₁, D₀, hlm0, hlmsq, rfl, hspeed, hΛchar, hΛ0, hlmΛ, hσΛ, hη0, hηΛ,
    hηv, hK1, hKa, by rw [hy₁]; linarith, by linarith, fun s hs => ?_⟩
  have harg : ξ₀ ≤ (c₁ - c₂) * s + 0 - -D₀ + y₁ := by
    have : 0 ≤ (c₁ - c₂) * s := mul_nonneg (by linarith) hs
    linarith
  refine ((htail _ harg).2).trans_lt ?_
  have e : K₁ * exp (-(lm * ((c₁ - c₂) * s + 0 - -D₀ + y₁))) =
      K₁ * exp (-(lm * (D₀ + y₁))) * exp (-(lm * (c₁ - c₂) * s)) := by
    rw [mul_assoc, ← exp_add]; ring_nf
  rw [e, mul_comm (exp (-(lm * (c₁ - c₂) * s)))]
  have hE := exp_pos (-(lm * (c₁ - c₂) * s))
  have : K₁ * exp (-(lm * (D₀ + y₁))) < expG Λ η K y₁ := by linarith
  have e2 : lm * (c₁ - c₂) * s = lm * (c₁ - c₂) * s := rfl
  nlinarith

/-- First limit of Theorem 1.3, from `u ≥ u̲`. -/
theorem terrace_left_limit (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {lm c₂ c₁ ρ Λ η K Q y₁ : ℝ}
    (hlm : 0 < lm) (hk : lm ^ 2 < 1 - a) (hc₂₁ : c₂ < c₁) (hy₁ : 0 ≤ y₁)
    (hsub : ∀ t, 0 ≤ t → ∀ x, terraceSub a lm c₂ c₁ ρ Λ η K 0 Q y₁ (t, x) ≤ u t x) :
    ∀ ε, 0 < ε → ε < c₂ → ∀ η' > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
      |u t x - 1| + |v t x| ≤ η' := by
  intro ε hε hεc η' hη'
  obtain ⟨-, -, -, hχanti, hχbot, -⟩ := hatChi_facts hlm hk
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, ∀ ξ, ξ ≤ Ξ → (1 - a) / 2 ≤ hatChi (1 - a) lm ξ := by
    have := hχbot.eventually (lt_mem_nhds (show (1 - a) / 2 < 1 - a by linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  have hlow : ∀ t, max 1 ((-Q - Ξ) / (ε / 2)) ≤ t → ∀ x, x ≤ (c₂ - ε / 2) * t - 0 →
      (1 - a) / 2 ≤ u t x := by
    intro t ht x hx
    have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
    have ht2 : (-Q - Ξ) / (ε / 2) ≤ t := (le_max_right _ _).trans ht
    rw [div_le_iff₀ (by positivity)] at ht2
    have hτ : suTau 0 (t, x) = t := by simp [suTau]; linarith
    have hy : suY c₁ 0 0 (t, x) < 0 := by
      simp only [suY, hτ, sub_zero]
      have : (c₂ - ε / 2) * t < c₁ * t := mul_lt_mul_of_pos_right (by linarith) (by linarith)
      linarith
    have h1 := terraceSub_of_neg (a := a) (lm := lm) (c₂ := c₂) (ρ := ρ) (Λ := Λ) (η := η)
      (K := K) (Q := Q) hy₁ hy
    rw [hτ] at h1
    have h2 : x - c₂ * t - Q ≤ Ξ := by linarith
    exact (hΞ _ h2).trans (h1.trans (hsub t (by linarith) x))
  have := tendsto_one_zero_of_left_lower hd hr ha₀ ha₁ hb hu₀I hv₀I hsol
    (show 0 < (1 - a) / 2 by linarith) hlow (ε / 2) (by positivity) η' hη'
  filter_upwards [this] with t h x hx
  exact h x (by linarith)

/-- Third limit of Theorem 1.3, from the barriers. -/
theorem terrace_right_limit (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {Λ x₀ c₁ lv : ℝ} (hΛ : 0 < Λ)
    (hσ : Λ + 1 / Λ < c₁) (hlv : 0 < lv)
    (hx₀ : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))))
    (hvbar : ∀ t, 0 ≤ t → ∀ x, v t x ≤ exp (-(lv * (x - c₁ * t)))) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
      |u t x| + |v t x| ≤ η := by
  intro ε hε η hη
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  have h1 : Tendsto (fun t : ℝ => exp (Λ * x₀) * exp (-(Λ * ((c₁ + ε - (Λ + 1 / Λ)) * t))))
      atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => Λ * ((c₁ + ε - (Λ + 1 / Λ)) * t)) atTop atTop :=
      (tendsto_id.const_mul_atTop (by linarith)).const_mul_atTop hΛ
    simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp this)).const_mul _
  have h2 : Tendsto (fun t : ℝ => exp (-(lv * (ε * t)))) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => lv * (ε * t)) atTop atTop :=
      (tendsto_id.const_mul_atTop hε).const_mul_atTop hlv
    exact tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp this)
  filter_upwards [h1.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity)),
    h2.eventually (gt_mem_nhds (show (0 : ℝ) < η / 2 by positivity)), eventually_ge_atTop 0]
    with t hu hv ht x hx
  rw [abs_of_nonneg (hmem t ht x).1.1, abs_of_nonneg (hmem t ht x).2.1]
  have e1 : exp (-(Λ * (x - (Λ + 1 / Λ) * t))) ≤
      exp (-(Λ * ((c₁ + ε - (Λ + 1 / Λ)) * t))) := exp_le_exp.2 (by nlinarith)
  have e2 : exp (-(lv * (x - c₁ * t))) ≤ exp (-(lv * (ε * t))) := exp_le_exp.2 (by nlinarith)
  have := mul_le_mul_of_nonneg_left e1 (exp_pos (Λ * x₀)).le
  linarith [hx₀ t ht x, hvbar t ht x]

/-- KPP barrier from an exponential bound on the initial datum. -/
theorem u_le_exp_of_init (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {A Λ : ℝ} (hA : 0 ≤ A) (hΛ : 0 < Λ)
    (h0 : ∀ x, u₀ x ≤ A * exp (-(Λ * x))) :
    ∀ t, 0 ≤ t → ∀ x, u t x ≤ A * exp (-(Λ * (x - (Λ + 1 / Λ) * t))) := by
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  intro t ht x
  have hchar : 0 ≤ Λ * (Λ + 1 / Λ) - 1 * Λ ^ 2 - 1 := by
    have : Λ * (1 / Λ) = 1 := by field_simp
    nlinarith
  exact le_expBarrier (D := 1) (ρ := 1) (lam := Λ) (c := Λ + 1 / Λ) (A := A) (K := a)
    one_pos zero_le_one hA hchar hU hsol.1 (e := fun p => a * v p.1 p.2)
    (fun p hp => by
      rw [hUeq p hp]; change _ = 1 * u p.1 p.2 * (1 - u p.1 p.2 - a * v p.1 p.2); ring)
    (fun p hp => by
      have h1 := hmem p.1 (le_of_lt hp.1) p.2
      exact ⟨mul_nonneg ha h1.2.1, by nlinarith [h1.2.2]⟩)
    (fun p hp => ⟨(hmem p.1 hp p.2).1.1, (hmem p.1 hp p.2).1.2⟩)
    (fun y => by change u 0 y ≤ _; rw [(hsol.2.2.2.2.2.1 y).1]; exact h0 y) t ht x

/-- Second limit of Theorem 1.3. -/
theorem terrace_middle_limit (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb : 1 < b) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {Λ x₀ c₁ c₂ lm : ℝ} (hΛ0 : 0 < Λ)
    (hσ : Λ + 1 / Λ < c₁) (hrd : 2 * Real.sqrt (r * d) < c₁)
    (hx₀ : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))))
    (hv₀ : ∀ x, min 1 (exp (-(lambdaV d r c₁ * x))) ≤ v₀ x)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hlm : lm = lambdaU a c₂) (hlmΛ : lm < Λ) (hlm0 : 0 < lm)
    (hΛchar : Λ ^ 2 - c₁ * Λ + lm * (c₁ - c₂) + 1 = 0) (hc₂a : 2 * Real.sqrt (1 - a) < c₂) :
    ∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
      (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro ε hε hεc η hη
  have hb0 : 0 < b := by linarith
  set ν := max (Λ + 1 / Λ) (2 * Real.sqrt (r * d)) with hν
  have hvinv := v_invasion_tail hd hr ha₀.le hb0 hu₀I hv₀I hsol (A := exp (Λ * x₀)) hΛ0 hx₀
    hv₀ (le_max_left _ _) (le_max_right _ _)
  obtain ⟨c', hc', hnn⟩ := hc₂
  set c := c₂ + ε / 2 with hc
  have hlc : lambdaU a c < lm := by
    rw [hlm]
    exact lambdaU_strictAntiOn ha₁ (Set.mem_Ici.2 hc₂a.le) (Set.mem_Ici.2 (by linarith))
      (by linarith)
  have hlc0 : 0 < lambdaU a c := lambdaU_pos ha₁ (by
    have : 0 ≤ 2 * Real.sqrt (1 - a) := by positivity
    linarith)
  have hΛσ : Λ * (c₁ - (Λ + 1 / Λ)) = lm * (c₁ - c₂) := by
    have : Λ * (Λ + 1 / Λ) = Λ ^ 2 + 1 := by field_simp
    nlinarith
  have hkey : lambdaU a c * (c₁ - c) < Λ * (c₁ - (Λ + 1 / Λ)) := by
    rw [hΛσ]
    have h1 : lambdaU a c * (c₁ - c) < lm * (c₁ - c) :=
      mul_lt_mul_of_pos_right hlc (by linarith)
    have h2 : lm * (c₁ - c) ≤ lm * (c₁ - c₂) := mul_le_mul_of_nonneg_left (by linarith) hlm0.le
    linarith
  exact upperLimit_of_barrier hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hΛ0 hx₀ hvinv (le_max_left _ _)
    (max_lt hσ hrd) ⟨c, c', by linarith, by linarith, hnn, hlc.trans hlmΛ, hkey⟩ ε hε η hη

/-- **Theorem 1.3, core**: the conclusion of `GirardinLam.thm1_3`. -/
theorem thm1_3_core (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    {c₁ c₂ : ℝ} (hc₁ : 2 * Real.sqrt (r * d) < c₁) (hc₂₁ : c₂ < c₁)
    (hc₂ : ∃ c' < c₂, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : fSpeed a c₂ < c₁) :
    ∃ u₀ v₀ : ℝ → ℝ, Continuous u₀ ∧ Continuous v₀ ∧
      (∀ x, u₀ x ∈ Set.Icc (0 : ℝ) 1 ∧ v₀ x ∈ Set.Icc (0 : ℝ) 1) ∧ u₀ ≠ 0 ∧ v₀ ≠ 0 ∧
      ∀ u v : ℝ → ℝ → ℝ, IsLVClassicalSolution d r a b u₀ v₀ u v →
        (∀ ε, 0 < ε → ε < c₂ → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, x < (c₂ - ε) * t →
          |u t x - 1| + |v t x| ≤ η) ∧
        (∀ ε, 0 < ε → ε < (c₁ - c₂) / 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x,
          (c₂ + ε) * t < x → x < (c₁ - ε) * t → |u t x| + |v t x - 1| ≤ η) ∧
        (∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, (c₁ + ε) * t < x →
          |u t x| + |v t x| ≤ η) := by
  have hb0 : 0 < b := by linarith
  have hc₂a : 2 * Real.sqrt (1 - a) < c₂ := by
    obtain ⟨c', hc', U, V, hW, hn⟩ := hc₂
    have := Competition.Internal.Wave.lvWave_two_mul_sqrt_le ha₀ ha₁ hb0 hW hn
    linarith
  obtain ⟨lm, Λ, η, K, y₁, D₀, hlm0, hlmsq, hlm, hspeed, hΛchar, hΛ0, hlmΛ, hσ, hη0, hηΛ, hηv,
    hK1, hKa, hy₁K, hy₁0, hint⟩ := exists_terrace_params hd hr ha₀ ha₁ hc₂a hc₂₁ hf
  set ρ := lm * (c₁ - c₂) with hρ
  have hρ0 : 0 ≤ ρ := mul_nonneg hlm0.le (by linarith)
  set lv := lambdaV d r c₁ with hlv
  have hlv0 : 0 < lv := lambdaV_pos hd hr (by have := Real.sqrt_nonneg (r * d); linarith)
  set w₀ : ℝ → ℝ := fun x => terraceSub a lm c₂ c₁ ρ Λ η K 0 (-D₀) y₁ (0, x) with hw₀
  set z₀ : ℝ → ℝ := fun x => min 1 (exp (-(lv * x))) with hz₀
  have hw₀c : Continuous w₀ :=
    (continuous_terraceSub hint).comp (continuous_const.prodMk continuous_id)
  have hz₀c : Continuous z₀ := by
    rw [hz₀]; fun_prop
  have hw₀I : ∀ x, w₀ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨terraceSub_nonneg _ _ _ _ _ _ _ _ _ _ _ _,
      terraceSub_le_one ha₀.le hlm0 hlmsq hρ0 hη0 hηΛ hK1 _⟩
  have hz₀I : ∀ x, z₀ x ∈ Set.Icc (0 : ℝ) 1 := fun x =>
    ⟨le_min zero_le_one (exp_pos _).le, min_le_left _ _⟩
  have hw₀ne : w₀ ≠ 0 := by
    intro h
    have hy : suY c₁ 0 0 ((0 : ℝ), (-1 : ℝ)) < 0 := by simp [suY, suTau]
    have h1 := terraceSub_of_neg (a := a) (lm := lm) (c₂ := c₂) (ρ := ρ) (Λ := Λ) (η := η)
      (K := K) (Q := -D₀) hy₁0 hy
    have h2 : w₀ (-1) = 0 := by rw [h]; rfl
    have h3 := ((hatChi_facts hlm0 hlmsq).2.2.1 ((-1 : ℝ) - c₂ * suTau 0 ((0 : ℝ), (-1 : ℝ)) -
      -D₀)).1
    have : terraceSub a lm c₂ c₁ ρ Λ η K 0 (-D₀) y₁ ((0 : ℝ), (-1 : ℝ)) = 0 := h2
    linarith
  have hz₀ne : z₀ ≠ 0 := by
    intro h
    have : z₀ 0 = 0 := by rw [h]; rfl
    simp [hz₀] at this
  refine ⟨w₀, z₀, hw₀c, hz₀c, fun x => ⟨hw₀I x, hz₀I x⟩, hw₀ne, hz₀ne, fun u v hsol => ?_⟩
  have hvbar : ∀ t, 0 ≤ t → ∀ x, v t x ≤ exp (-(lv * (x - c₁ * t))) := by
    have := v_le_exp hd hr ha₀.le hb0.le hw₀I hz₀I hsol (M := 1) hc₁.le (fun x => by
      rw [abs_le]
      have h1 : z₀ x ≤ exp (-(lv * x)) := min_le_right _ _
      have h2 : z₀ x * exp (lambdaV d r c₁ * x) ≤ 1 := by
        rw [← hlv]
        calc z₀ x * exp (lv * x) ≤ exp (-(lv * x)) * exp (lv * x) :=
              mul_le_mul_of_nonneg_right h1 (exp_pos _).le
          _ = 1 := by rw [← exp_add]; simp
      have h3 : 0 ≤ z₀ x * exp (lambdaV d r c₁ * x) :=
        mul_nonneg (hz₀I x).1 (exp_pos _).le
      constructor <;> linarith)
    intro t ht x
    simpa using this t ht x
  have hsub := lvClassical_ge_terraceSub hd hr ha₀.le hb0.le hw₀I hz₀I hsol hlm0 hlmsq hspeed
    hρ0 hΛchar hη0 hηΛ hηv hK1 hKa le_rfl hvbar hint
    (fun x => le_of_eq (by rw [(hsol.2.2.2.2.2.1 x).1]))
  have hx₀ : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * y₁) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))) := by
    have := u_le_exp_of_init hd hr ha₀.le hb0.le hw₀I hz₀I hsol (exp_pos (Λ * (0 + y₁))).le hΛ0
      (fun x => terraceSub_init_le ha₀.le hlm0 hlmsq hρ0 hη0 hηΛ hK1 hy₁0 x)
    simpa using this
  refine ⟨terrace_left_limit hd hr ha₀ ha₁ hb hw₀I hz₀I hsol hlm0 hlmsq hc₂₁ hy₁0 hsub,
    terrace_middle_limit hd hr ha₀ ha₁ hb hw₀I hz₀I hsol hΛ0 hσ hc₁ hx₀ (fun x => le_rfl) hc₂
      hlm hlmΛ hlm0 hΛchar hc₂a,
    terrace_right_limit hd hr ha₀.le hb0.le hw₀I hz₀I hsol hΛ0 hσ hlv0 hx₀ hvbar⟩

end GirardinLam.Internal

end
