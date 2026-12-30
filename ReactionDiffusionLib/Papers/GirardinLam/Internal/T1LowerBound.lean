/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.MovingBump
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVConeLimit
import Mathlib.Topology.Algebra.Support
import ReactionDiffusionLib.Papers.GirardinLam.Internal.Beta

/-!
# Lower bound for `u` up to speed `c₃ < 2` when `2√(rd) < c₃`

Step of the proof of Theorem 1.1(1) (our route differs from the paper's: no Lewis–Li–Weinberger,
no Du–Lin steady state).
With `2√(rd) < c₁ < c₂ < c₃ < 2`: `v ≤ η` on `x ≥ c₂t + X` (`v_le_exp`, `v₀` compactly
supported), where `u` is a supersolution of `w_t − w_xx = w(μ − w)`, `μ = 1 − aη > c₃²/4`; moving
cosine bumps with speeds in `[c₂, c₃]` give `u ≥ ε_b` on `xs + c₂(t−1) ≤ x ≤ xs + c₃(t−1)`
(`bump_le_rightHalf`). Stationary bumps of `w(1 − a − w)` (valid everywhere since `v ≤ 1`),
switched on when the zone passes, give `u ≥ ε₀` on `y₀ ≤ x ≤ xs + R₀ + c₂(t−1)`; the
hair-trigger cone covers `x⋆ − c_h t ≤ x ≤ y₀` (`c_h = √(1−a)`).

## Main statements

* `exists_v_small`, `t1_lower_bound`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- For `v₀` compactly supported and `c₁ ≥ 2√(rd)`: `v ≤ M e^{−λ_v(c₁)(x − c₁t)}`. -/
theorem exists_v_exp_bound (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hv₀supp : HasCompactSupport v₀) {c₁ : ℝ}
    (hc₁ : 2 * Real.sqrt (r * d) ≤ c₁) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t, 0 ≤ t → ∀ x, v t x ≤ M * exp (-(lambdaV d r c₁ * (x - c₁ * t))) := by
  have hc0 : 0 < c₁ := lt_of_lt_of_le (by positivity) hc₁
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1
    hv₀supp.isCompact.isBounded
  set M := exp (lambdaV d r c₁ * |R|) with hM
  refine ⟨M, (exp_pos _).le, v_le_exp hd hr ha hb hu₀I hv₀I hsol hc₁ fun x => ?_⟩
  by_cases hx : x ∈ tsupport v₀
  · have h1 := hR hx
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at h1
    rw [abs_mul, abs_of_nonneg (hv₀I x).1, abs_of_pos (exp_pos _)]
    have h2 : exp (lambdaV d r c₁ * x) ≤ M := by
      apply exp_le_exp.2
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self x, le_abs_self R])
        (lambdaV_pos hd hr hc0).le
    calc v₀ x * exp (lambdaV d r c₁ * x) ≤ 1 * M :=
          mul_le_mul (hv₀I x).2 h2 (exp_pos _).le zero_le_one
      _ = M := one_mul _
  · rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]; exact (exp_pos _).le

/-- **Lower bound for `u`** on `x⋆ − √(1−a) t ≤ x ≤ xs + c₃(t − 1)` for large `t`, when
`2√(rd) < c₃ < 2`. -/
theorem t1_lower_bound (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c₃ : ℝ}
    (hc₃ : 2 * Real.sqrt (r * d) < c₃) (hc₃2 : c₃ < 2) :
    ∃ κ > (0 : ℝ), ∃ T xstar xs : ℝ, ∀ t, T ≤ t → ∀ x,
      xstar - Real.sqrt (1 - a) * t ≤ x → x ≤ xs + c₃ * (t - 1) → κ ≤ u t x := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb hu₀I hv₀I hsol
  have hpos := lvClassical_u_pos hd hr ha₀.le hb hu₀I hv₀I hsol hu₀ne
  set s0 := 2 * Real.sqrt (r * d) with hs0
  have hs00 : 0 < s0 := by rw [hs0]; positivity
  have hs0c : s0 < c₃ := by rw [hs0]; exact hc₃
  set c₂ := (s0 + c₃) / 2 with hc₂
  set c₁ := (s0 + c₂) / 2 with hc₁
  have h12 : c₁ < c₂ := by rw [hc₁, hc₂]; linarith
  have h23 : c₂ < c₃ := by rw [hc₂]; linarith
  have hc₁0 : 0 < c₁ := by rw [hc₁, hc₂]; linarith
  have hc₂0 : 0 < c₂ := hc₁0.trans h12
  have hc₃0 : 0 < c₃ := hc₂0.trans h23
  -- `v ≤ η` on `x ≥ c₂ t + X`
  obtain ⟨M, hM0, hvexp⟩ := exists_v_exp_bound hd hr ha₀.le hb hu₀I hv₀I hsol hv₀supp
    (c₁ := c₁) (by rw [hc₁, hc₂, ← hs0]; linarith)
  set lam := lambdaV d r c₁ with hlam
  have hlam0 : 0 < lam := by rw [hlam]; exact lambdaV_pos hd hr hc₁0
  set μ := (1 + c₃ ^ 2 / 4) / 2 with hμ
  have hμ1 : μ < 1 := by rw [hμ]; nlinarith
  have hμc : c₃ ^ 2 / 4 < μ := by rw [hμ]; nlinarith
  set η := (1 - μ) / a with hη
  have hη0 : 0 < η := by rw [hη]; exact div_pos (by linarith) ha₀
  have haη : 1 - a * η = μ := by rw [hη]; field_simp; ring
  set Xη := max 0 (log (M / η + 1) / lam) with hXη
  have hvsmall : ∀ t, 0 ≤ t → ∀ x, c₂ * t + Xη ≤ x → v t x ≤ η := by
    intro t ht x hx
    have h1 := hvexp t ht x
    have h2 : log (M / η + 1) / lam ≤ x - c₁ * t := by
      have := le_max_right 0 (log (M / η + 1) / lam)
      have := mul_le_mul_of_nonneg_right h12.le ht
      linarith
    have h3 : log (M / η + 1) ≤ lam * (x - c₁ * t) := by
      rwa [div_le_iff₀ hlam0, mul_comm] at h2
    have h4 : M * exp (-(lam * (x - c₁ * t))) ≤ η := by
      have h5 : M / η + 1 ≤ exp (lam * (x - c₁ * t)) := by
        rw [← exp_log (show 0 < M / η + 1 by positivity)]; exact exp_le_exp.2 h3
      rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      have : M / η ≤ exp (lam * (x - c₁ * t)) := by linarith
      rwa [div_le_iff₀ hη0, mul_comm] at this
    linarith
  -- the moving zone
  set g₀ := μ - c₃ ^ 2 / 4 with hg₀
  have hg₀0 : 0 < g₀ := by rw [hg₀]; linarith
  set ω := Real.sqrt (g₀ / 2) with hω
  have hω0 : 0 < ω := Real.sqrt_pos.2 (by positivity)
  have hω2 : ω ^ 2 = g₀ / 2 := Real.sq_sqrt (by positivity)
  set R := π / (2 * ω) with hR
  have hR0 : 0 < R := by positivity
  set E := exp (c₃ / (2 * 1) * R) with hE
  have hE0 : 0 < E := exp_pos _
  set ℓ := c₂ * 1 + Xη with hℓ
  set xs := ℓ + R with hxs
  have hc1 : ContinuousOn (fun x => u 1 x) (Icc (xs - R) (xs + R)) :=
    (hsol.1.comp (Continuous.prodMk_right (1 : ℝ)).continuousOn
      (fun x _ => ⟨zero_le_one, trivial⟩)).mono (subset_univ _)
  obtain ⟨xm, hxm, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by linarith)) hc1
  have hm0 : 0 < u 1 xm := hpos 1 one_pos xm
  set εb := min (g₀ / 2 / E) (u 1 xm / E) with hεb
  have hεb0 : 0 < εb := lt_min (by positivity) (by positivity)
  have hεbE : εb * E ≤ g₀ / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (g₀ / 2 / E) (u 1 xm / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  have hεbm : εb * E ≤ u 1 xm := by
    have := mul_le_mul_of_nonneg_right (min_le_right (g₀ / 2 / E) (u 1 xm / E)) hE0.le
    rwa [div_mul_cancel₀ _ hE0.ne'] at this
  clear_value s0 c₂ c₁ lam μ η Xη g₀ ω R E ℓ xs εb
  have hzone : ∀ t, 2 ≤ t → ∀ x, xs + c₂ * (t - 1) ≤ x → x ≤ xs + c₃ * (t - 1) →
      εb ≤ u t x := by
    intro t ht x hx1 hx2
    have ht1 : 0 < t - 1 := by linarith
    obtain ⟨c, hc⟩ : ∃ c, c = (x - xs) / (t - 1) := ⟨_, rfl⟩
    have hcc2 : c₂ ≤ c := by rw [hc, le_div_iff₀ ht1]; linarith
    have hcc3 : c ≤ c₃ := by rw [hc, div_le_iff₀ ht1]; linarith
    have key := bump_le_rightHalf hd hr ha₀ hb hu₀I hv₀I hsol (t₀ := 1) (μ := μ) (c := c)
      (c' := c₃) (cl := c₂) (ℓ := ℓ) (ε := εb) (ω := ω) (xs := xs) one_pos hεb0 hω0
      (by rw [abs_of_nonneg (by linarith)]; exact hcc3) hcc2 (by rw [hxs, hR])
      (by rw [← hR, ← hE, hω2]; linarith)
      (fun s hs y hy => by
        have hv := hvsmall s (by linarith) y (by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ s by linarith) hc₂0.le
          simp only [hℓ] at hy; nlinarith)
        have h1 := hmem s (by linarith) y
        have : a * v s y ≤ a * η := mul_le_mul_of_nonneg_left hv ha₀.le
        rw [← haη]
        exact mul_le_mul_of_nonneg_left (by linarith) h1.1.1)
      (fun y hy => by
        rw [← hR, ← hE]
        rw [abs_le] at hy
        exact hεbm.trans (hmin ⟨by linarith, by linarith⟩)) t (by linarith) x
    have e : x - xs - c * (t - 1) = 0 := by rw [hc]; field_simp; ring
    have hpi : 0 < π / (2 * ω) := by positivity
    have e1 : max (-(π / (2 * ω))) (min (x - xs - c * (t - 1)) (π / (2 * ω))) = 0 := by
      rw [e, min_eq_left hpi.le, max_eq_right (by linarith)]
    have e2 : cosBump 1 c εb ω 0 = εb := by simp [cosBump]
    rw [e1, e2] at key
    exact key
  -- stationary bumps behind the zone
  set ω₀ := Real.sqrt ((1 - a) / 2) with hω₀
  have hω₀0 : 0 < ω₀ := Real.sqrt_pos.2 (by linarith)
  have hω₀2 : ω₀ ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith)
  set R₀ := π / (2 * ω₀) with hR₀
  have hR₀0 : 0 < R₀ := by positivity
  set ε₀ := min ((1 - a) / 2) εb with hε₀
  have hε₀0 : 0 < ε₀ := lt_min (by linarith) hεb0
  set y₀ := xs + R₀ + max (2 * c₂) (2 * R₀ * c₂ / (c₃ - c₂)) with hy₀
  have hε₀a : ε₀ ≤ (1 - a) / 2 := by rw [hε₀]; exact min_le_left _ _
  have hε₀b : ε₀ ≤ εb := by rw [hε₀]; exact min_le_right _ _
  clear_value ω₀ R₀ ε₀ y₀
  have hstat : ∀ t, ∀ x, y₀ ≤ x → x ≤ xs + R₀ + c₂ * (t - 1) → ε₀ ≤ u t x := by
    intro t x hx1 hx2
    obtain ⟨ty, hty⟩ : ∃ ty, ty = 1 + (x - R₀ - xs) / c₂ := ⟨_, rfl⟩
    have hm1 : 2 * c₂ ≤ x - R₀ - xs := by
      have := le_max_left (2 * c₂) (2 * R₀ * c₂ / (c₃ - c₂)); linarith
    have hm2 : 2 * R₀ * c₂ / (c₃ - c₂) ≤ x - R₀ - xs := by
      have := le_max_right (2 * c₂) (2 * R₀ * c₂ / (c₃ - c₂)); linarith
    have hcty : c₂ * (ty - 1) = x - R₀ - xs := by
      rw [hty, add_sub_cancel_left, mul_div_cancel₀ _ hc₂0.ne']
    have hty3 : 3 ≤ ty := by
      by_contra hlt
      push Not at hlt
      have : c₂ * (ty - 1) < c₂ * 2 := mul_lt_mul_of_pos_left (by linarith) hc₂0
      linarith
    have htyt : ty ≤ t := by
      by_contra hlt
      push Not at hlt
      have : c₂ * (t - 1) < c₂ * (ty - 1) := mul_lt_mul_of_pos_left (by linarith) hc₂0
      linarith
    have hc3ty : x + R₀ ≤ xs + c₃ * (ty - 1) := by
      have h1 : c₃ * (ty - 1) = c₃ / c₂ * (x - R₀ - xs) := by
        rw [hty]; field_simp; ring
      rw [h1]
      have h2 : 2 * R₀ ≤ (c₃ - c₂) / c₂ * (x - R₀ - xs) := by
        rw [div_le_iff₀ (by linarith)] at hm2
        rw [div_mul_eq_mul_div, le_div_iff₀ hc₂0]; linarith
      have h3 : c₃ / c₂ * (x - R₀ - xs) = (x - R₀ - xs) + (c₃ - c₂) / c₂ * (x - R₀ - xs) := by
        field_simp; ring
      linarith
    have hE₀ : exp (0 / (2 * 1) * (π / (2 * ω₀))) = 1 := by simp
    have hμ₀ : 1 * ω₀ ^ 2 + 0 ^ 2 / (4 * 1) + ε₀ * exp (0 / (2 * 1) * (π / (2 * ω₀))) ≤
        1 - a := by
      rw [hE₀, hω₀2, mul_one]
      norm_num
      linarith
    have hsup₀ : ∀ s, ty < s → ∀ y, x - R₀ - 1 + 0 * (s - ty) < y →
        u s y * ((1 - a) - u s y) ≤ u s y * (1 - u s y - a * v s y) := by
      intro s hs y _
      have h1 := hmem s (by linarith) y
      have : a * v s y ≤ a * 1 := mul_le_mul_of_nonneg_left h1.2.2 ha₀.le
      exact mul_le_mul_of_nonneg_left (by linarith) h1.1.1
    have hinit₀ : ∀ y, |y - x| ≤ π / (2 * ω₀) →
        ε₀ * exp (0 / (2 * 1) * (π / (2 * ω₀))) ≤ u ty y := by
      intro y hy
      rw [hE₀, mul_one]
      rw [← hR₀, abs_le] at hy
      have hy1 : xs + c₂ * (ty - 1) ≤ y := by rw [hcty]; linarith
      have hy2 : y ≤ xs + c₃ * (ty - 1) := by linarith
      exact hε₀b.trans (hzone ty (by linarith) y hy1 hy2)
    have hℓ₀ : x - R₀ - 1 + π / (2 * ω₀) ≤ x := by rw [← hR₀]; linarith
    have key := bump_le_rightHalf hd hr ha₀ hb hu₀I hv₀I hsol (t₀ := ty) (μ := 1 - a) (c := 0)
      (c' := 0) (cl := 0) (ℓ := x - R₀ - 1) (ε := ε₀) (ω := ω₀) (xs := x) (by linarith) hε₀0
      hω₀0 (by norm_num) le_rfl hℓ₀ hμ₀ hsup₀ hinit₀ t htyt x
    have hpi : 0 < π / (2 * ω₀) := by positivity
    have e : max (-(π / (2 * ω₀))) (min (x - x - 0 * (t - ty)) (π / (2 * ω₀))) = 0 := by
      rw [sub_self, zero_mul, sub_zero, min_eq_left hpi.le, max_eq_right (by linarith)]
    have e2 : cosBump 1 0 ε₀ ω₀ 0 = ε₀ := by simp [cosBump]
    rw [e, e2] at key
    exact key
  -- the hair-trigger cone
  set ch := Real.sqrt (1 - a) with hch
  have hch0 : 0 < ch := Real.sqrt_pos.2 (by linarith)
  clear_value ch
  obtain ⟨κh, hκh, Th, xh, hcone⟩ := exists_cone_lower_bound hd hr ha₀ ha₁ hb hu₀I hv₀I hsol
    hu₀ne (c := ch) (by linarith)
  refine ⟨min κh ε₀, lt_min hκh hε₀0, max (max Th 2) ((y₀ - xh) / ch + 1), xh, xs,
    fun t ht x hx1 hx2 => ?_⟩
  have htTh : Th ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht2 : 2 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have hty : (y₀ - xh) / ch + 1 ≤ t := (le_max_right _ _).trans ht
  have hy₀t : y₀ ≤ xh + ch * t := by
    have h1 := (div_le_iff₀ hch0).1 (show (y₀ - xh) / ch ≤ t - 1 by linarith)
    have h2 : (t - 1) * ch ≤ ch * t := by
      have := mul_le_mul_of_nonneg_right (show t - 1 ≤ t by linarith) hch0.le
      linarith
    linarith
  rcases le_or_gt x y₀ with h | h
  · exact (min_le_left _ _).trans (hcone t htTh x (by rw [abs_le]; constructor <;> linarith))
  rcases le_or_gt x (xs + R₀ + c₂ * (t - 1)) with h' | h'
  · exact (min_le_right _ _).trans (hstat t x h.le h')
  · have hx1' : xs + c₂ * (t - 1) ≤ x := by linarith only [h', hR₀0]
    have := hzone t ht2 x hx1' hx2
    exact (min_le_right _ _).trans (hε₀b.trans this)

/-- **Convergence to `(1, 0)` on `0 ≤ x < (2 − ε)t`** when `2√(rd) < 2` (`b > 1`). -/
theorem t1_convergence (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1) (hu₀ne : u₀ ≠ 0)
    (hv₀supp : HasCompactSupport v₀) (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hrd : 2 * Real.sqrt (r * d) < 2) :
    ∀ ε, 0 < ε → ε < 2 → ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, 0 ≤ x → x < (2 - ε) * t →
      |u t x - 1| + |v t x| ≤ η := by
  intro ε hε hε2 η hη
  have hb0 : 0 < b := by linarith
  set c₃ := max (2 - ε / 2) ((2 * Real.sqrt (r * d) + 2) / 2) with hc₃
  have hc₃a : 2 - ε / 2 ≤ c₃ := le_max_left _ _
  have hc₃b : 2 * Real.sqrt (r * d) < c₃ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hc₃2 : c₃ < 2 := max_lt (by linarith) (by linarith)
  obtain ⟨κ, hκ, T, xstar, xs, hlow⟩ := t1_lower_bound hd hr ha₀ ha₁ hb0.le hu₀I hv₀I hu₀ne
    hv₀supp hsol hc₃b hc₃2
  set ch := Real.sqrt (1 - a) with hch
  have hch0 : 0 < ch := Real.sqrt_pos.2 (by linarith)
  set T' := max (max T 0) (max (2 * |xstar| / ch) (8 * |c₃ - xs| / ε)) with hT'
  have hcone : ∀ t, T' ≤ t → ∀ x, -(ch / 2) * t - 0 ≤ x → x ≤ (c₃ - ε / 8) * t - 0 →
      κ ≤ u t x := by
    intro t ht x h1 h2
    have ht0 : T ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
    have htp : 0 ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
    have ht1 : 2 * |xstar| / ch ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
    have ht2 : 8 * |c₃ - xs| / ε ≤ t := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
    rw [div_le_iff₀ hch0] at ht1
    rw [div_le_iff₀ hε] at ht2
    refine hlow t ht0 x ?_ ?_
    · have := le_abs_self xstar; nlinarith
    · have := le_abs_self (c₃ - xs); nlinarith
  have hconv := tendsto_one_zero_of_cone_lower hd hr ha₀ ha₁ hb hu₀I hv₀I hsol hκ hcone
    (min (ε / 8) (ch / 4)) (lt_min (by positivity) (by positivity)) η hη
  filter_upwards [hconv, eventually_ge_atTop 0] with t h ht x hx0 hx
  have hm1 := min_le_left (ε / 8) (ch / 4)
  have hm2 := min_le_right (ε / 8) (ch / 4)
  refine h x ?_ ?_
  · nlinarith
  · nlinarith

end GirardinLam.Internal

end
