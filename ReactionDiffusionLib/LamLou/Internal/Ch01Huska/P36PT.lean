/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Back

/-!
# Positivity transfer near the boundary (internal)

`p36_pt₀`: under `P36Scale` and `P36Hyp` at scale `r`, positivity `v ≥ m` on `B(w, d_w/128)`
(`d_w = dist(w, Ωᶜ)`, `‖w − x₀‖ ≤ 5r/4`) at a time `t_s ∈ [t₀ − 4r², t₀ − 1.9 r²]` gives
`v(Y) ≥ c₀ g^{⌈45 |log(H/d_w)|⌉} m` for every `Y ∈ Q_r(X₀)`, `H = r/64`, with `c₀ > 0` and
`g ∈ (0, 1]` depending only on `n, κ, λ, Λ`. The chain: `chain_front` to the hub, `chain_wait`,
then `back_int` or `back_bdry`. `p36_pt` starts from a smaller ball `B(w, ρ₀/8)` and first grows
it at `w` (`chain_grow`, `L_g` steps, factor `g'^{L_g}`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.p36_pt`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.chain_grow`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem pow_min_one_le {γ : ℝ} (hγ : 0 < γ) (k : ℕ) : min γ 1 ^ k ≤ γ ^ k :=
  pow_le_pow_left₀ (le_min hγ.le zero_le_one) (min_le_left _ _) k

theorem pow_le_pow_of_le_one' {g : ℝ} (hg0 : 0 ≤ g) (hg1 : g ≤ 1) {k K : ℕ} (hk : k ≤ K) :
    g ^ K ≤ g ^ k :=
  pow_le_pow_of_le_one hg0 hg1 hk

/-- **Growth at a point**: from `v ≥ m` on `B(w, ρ₀/8)` to `v ≥ γ₂^{L_g} m` on `B(w, d_w/128)`,
with radii `(d_w/16) 4^{i − L_g}`, `i ≤ L_g`. -/
theorem chain_grow {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {w : 𝔼}
    (hw : w ∈ Ω) (hwx : ‖w - X₀.1‖ ≤ 5 * r / 4) {ρ₀ : ℝ} {Lg : ℕ}
    (hLg : infDist w Ωᶜ / 16 ≤ ρ₀ * 4 ^ Lg)
    {ts m : ℝ} (hm : 0 ≤ m) (hts0 : X₀.2 - (4 * r) ^ 2 < ts)
    (hts1 : ts + 2 * (infDist w Ωᶜ / 16) ^ 2 < X₀.2)
    (h0 : ∀ x ∈ ball w (ρ₀ / 8), m ≤ v (x, ts)) :
    ∃ t' : ℝ, ts ≤ t' ∧ t' ≤ ts + (infDist w Ωᶜ / 16) ^ 2 ∧
      ∀ x ∈ ball w (infDist w Ωᶜ / 128), γ₂ ^ Lg * m ≤ v (x, t') := by
  have hr := hs.hr
  have hNb0 : 0 < Nb := by linarith
  obtain ⟨xw, hxw, hwe, hwb, hd⟩ := hs.foot hw
  set dw := infDist w Ωᶜ with hdw
  have hdx : dw ≤ ‖w - X₀.1‖ := by
    have : X₀.1 ∈ Ωᶜ := fun h' => by
      have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
    have := infDist_le_dist_of_mem (x := w) this
    rwa [dist_eq_norm] at this
  have hwball : ball w dw ⊆ ball X₀.1 (4 * r) := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u w X₀.1
    linarith
  have h4L : (0 : ℝ) < 4 ^ Lg := by positivity
  set ρs : ℕ → ℝ := fun i => dw / 16 * 4 ^ i / 4 ^ Lg with hρs
  have hρs0 : ∀ i, 0 < ρs i := fun i => by simp only [hρs]; positivity
  have hρsle : ∀ i ≤ Lg, ρs i ≤ dw / 16 := fun i hi => by
    simp only [hρs]
    rw [div_le_iff₀ h4L]
    have : (4 : ℝ) ^ i ≤ 4 ^ Lg := pow_le_pow_right₀ (by norm_num) hi
    have : 0 ≤ dw / 16 := by positivity
    nlinarith
  have hlast : ρs Lg = dw / 16 := by simp only [hρs]; field_simp
  have hρs00 : ρs 0 ≤ ρ₀ := by
    simp only [hρs, pow_zero, mul_one]
    rw [div_le_iff₀ h4L]; exact hLg
  have hnest4 : ∀ i, ρs (i + 1) = 4 * ρs i := fun i => by simp only [hρs]; rw [pow_succ]; ring
  have hsq : ∀ i, ρs i ^ 2 = (dw / 16) ^ 2 * 16 ^ i / 16 ^ Lg := fun i => by
    simp only [hρs]
    rw [div_pow, mul_pow, ← pow_mul, ← pow_mul]
    have e : ((4 : ℝ) ^ 2) = 16 := by norm_num
    rw [show i * 2 = 2 * i by ring, show Lg * 2 = 2 * Lg by ring, pow_mul, pow_mul, e]
  clear_value ρs
  have hdw54 : dw ≤ 5 * r / 4 := hdx.trans hwx
  have hsqnn : ∀ i, 0 ≤ ∑ j ∈ Finset.range i, ρs j ^ 2 :=
    fun i => Finset.sum_nonneg fun j _ => sq_nonneg (ρs j)
  have hsum : ∀ i ≤ Lg, ∑ j ∈ Finset.range i, ρs j ^ 2 ≤ (dw / 16) ^ 2 := by
    intro i hi
    have h16 : (0 : ℝ) < 16 ^ Lg := by positivity
    calc ∑ j ∈ Finset.range i, ρs j ^ 2
        = (dw / 16) ^ 2 / 16 ^ Lg * ∑ j ∈ Finset.range i, (16 : ℝ) ^ j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [hsq]; ring
      _ ≤ (dw / 16) ^ 2 / 16 ^ Lg * 16 ^ Lg := by
          gcongr
          have hg := geom_sum_eq (x := (16 : ℝ)) (by norm_num) i
          rw [hg]
          have : (16 : ℝ) ^ i ≤ 16 ^ Lg := pow_le_pow_right₀ (by norm_num) hi
          rw [div_le_iff₀ (by norm_num)]
          linarith
      _ = (dw / 16) ^ 2 := by field_simp
  set tsq : ℕ → ℝ := fun i => ts + 47 / 64 / Nb * ∑ j ∈ Finset.range i, ρs j ^ 2 with htsq
  have hcoef : 0 ≤ 47 / 64 / Nb := div_nonneg (by norm_num) hNb0.le
  have htsq_le : ∀ i ≤ Lg, tsq i ≤ ts + (dw / 16) ^ 2 := by
    intro i hi
    simp only [htsq]
    have h1 := hsum i hi
    have h2 : 47 / 64 / Nb * ∑ j ∈ Finset.range i, ρs j ^ 2 ≤
        ∑ j ∈ Finset.range i, ρs j ^ 2 := by
      rw [div_mul_eq_mul_div]
      refine (div_le_self (mul_nonneg (by norm_num) (hsqnn i)) hNb).trans ?_
      have := hsqnn i
      linarith
    linarith
  have htsq_ge : ∀ i, ts ≤ tsq i := by
    intro i; simp only [htsq]
    have := mul_nonneg hcoef (hsqnn i)
    linarith
  have hW' := hW Ω κ ω r X₀ a b p c p0 v h (fun _ => w) ρs tsq Lg m hm
    (fun i hi => by
      have h1 := hρsle i hi
      exact ⟨hρs0 i, by linarith [hs.hr1]⟩)
    (fun i hi => (closedBall_subset_ball (by have := hρsle i hi; linarith)).trans hwb)
    (fun i hi => (ball_subset_ball (by have := hρsle i hi; linarith)).trans hwball)
    (fun i _ => by
      refine ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
      rw [hnest4 i]; linarith)
    (fun i _ => by
      simp only [htsq, Finset.sum_range_succ]
      have h0' : 0 ≤ ρs i ^ 2 := sq_nonneg _
      constructor
      · have : ρs i ^ 2 * (47 / 64) / Nb = 47 / 64 / Nb * ρs i ^ 2 := by ring
        rw [this]; linarith
      · have : 47 / 64 / Nb * ρs i ^ 2 ≤ ρs i ^ 2 * (63 / 64) / Nb := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by linarith) hNb0.le
        linarith)
    (by simpa [htsq] using hts0)
    (fun i hi => by
      have h1 := htsq_le i hi
      have h2 : ρs i ^ 2 * (63 / 64) / Nb ≤ (dw / 16) ^ 2 := by
        refine (div_le_self (mul_nonneg (sq_nonneg _) (by norm_num)) hNb).trans ?_
        have := pow_le_pow_left₀ (hρs0 i).le (hρsle i hi) 2
        have := sq_nonneg (ρs i)
        linarith
      linarith)
    (by
      intro x hx
      have e : tsq 0 = ts := by simp [htsq]
      rw [e]
      exact h0 x (ball_subset_ball (by linarith) hx))
  refine ⟨tsq Lg, htsq_ge Lg, htsq_le Lg le_rfl, fun x hx => ?_⟩
  have := hW'.1 Lg le_rfl x (by rw [hlast]; convert hx using 2; ring)
  exact this

/-- **Positivity transfer** from a ball of radius `d_w/128`. -/
theorem p36_pt₀ (hN : 0 < n) {κ lam Λ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ g c₀ : ℝ, 0 < g ∧ g ≤ 1 ∧ 0 < c₀ ∧
      ∀ (Ω : Set 𝔼) (ω : ℝ → ℝ) (r r₀ K L δω : ℝ) (X₀ : 𝔼 × ℝ)
        (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ),
      P36Scale Ω r₀ K L r X₀.1 → P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v →
      (∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32) → r / 16 < δω →
      ∀ (w : 𝔼) (ts m : ℝ), w ∈ Ω → ‖w - X₀.1‖ ≤ 5 * r / 4 → X₀.2 - 4 * r ^ 2 ≤ ts →
      ts ≤ X₀.2 - 19 / 10 * r ^ 2 → 0 ≤ m →
      (∀ x ∈ ball w (infDist w Ωᶜ / 128), m ≤ v (x, ts)) →
      ∀ Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * m ≤ v Y := by
  obtain ⟨Nb, hNb, γ₂, hγ₂, hW⟩ := p36_walk hN hlam hΛ
  obtain ⟨Nb₁, hNb₁, γ₁, hγ₁, hbd⟩ := p36_bdry hN hκ hlam hΛ
  set g : ℝ := min γ₂ 1 with hg
  have hg0 : 0 < g := lt_min hγ₂ one_pos
  have hg1 : g ≤ 1 := min_le_right _ _
  set g₁ : ℝ := min γ₁ 1 with hg₁
  have hg₁0 : 0 < g₁ := lt_min hγ₁ one_pos
  have hg₁1 : g₁ ≤ 1 := min_le_right _ _
  set Wm : ℕ := ⌈4 * Nb * (64 / 63) * 1048576⌉₊ + 1 with hWm
  set θ : ℝ := min κ 1 / 4 with hθ
  have hθ0 : 0 < θ := by have := lt_min hκ one_pos; positivity
  set JY : ℕ := ⌈45 * Real.log (max (4 / θ) 64)⌉₊ + 1 with hJY
  have hJY2 : 2 ≤ JY := by
    have h1 : 0 < 45 * Real.log (max (4 / θ) 64) := by
      have : 1 < max (4 / θ) 64 := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      have := Real.log_pos this
      positivity
    have := Nat.ceil_pos.2 h1
    rw [hJY]; omega
  set E : ℕ := 1 + 16384 + Wm + (16384 + JY + 1) + 3 with hE
  refine ⟨g, g ^ E * g₁, hg0, hg1, by positivity, ?_⟩
  intro Ω ω r r₀ K L δω X₀ a b p c p0 v hs h hωs hδ w ts m hw hwx hts0 hts1 hm h0 Y hY
  have hr := hs.hr
  have hr2 : 0 < r ^ 2 := by positivity
  have hNb0 : 0 < Nb := by linarith
  set dw := infDist w Ωᶜ with hdw
  set J₁ : ℕ := ⌈45 * |Real.log (r / 64 / dw)|⌉₊ with hJ₁
  -- front
  have hfront := chain_front hW hNb hγ₂ hs h hw hwx hm (by nlinarith) (by linarith) h0
  rw [← hdw] at hfront
  set t₃ : ℝ := ts + 47 / 64 / Nb * nlS dw (r / 64) + 16384 * (47 / 64 * (r / 1024) ^ 2 / Nb)
    with ht₃
  have hdwpos : 0 < dw := by
    obtain ⟨-, -, -, -, hd⟩ := hs.foot hw; exact hd
  have hdwle : dw ≤ ‖w - X₀.1‖ := by
    have : X₀.1 ∈ Ωᶜ := fun h' => by
      have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
    have := infDist_le_dist_of_mem (x := w) this
    rwa [dist_eq_norm] at this
  have ht₃le : t₃ ≤ ts + 46 / 100 * r ^ 2 := by
    have hnS := nlS_le hdwpos (show (0 : ℝ) < r / 64 by positivity)
    have hmax : max dw (r / 64) ≤ 5 * r / 4 := max_le (hdwle.trans hwx) (by linarith)
    have hmax2 : max dw (r / 64) ^ 2 ≤ (5 * r / 4) ^ 2 :=
      pow_le_pow_left₀ (le_max_of_le_left hdwpos.le) hmax 2
    have h1 : 47 / 64 / Nb * nlS dw (r / 64) ≤ 47 / 64 * nlS dw (r / 64) := by
      rw [div_mul_eq_mul_div]
      exact div_le_self (by have := nlS_nonneg dw (r / 64); positivity) hNb
    have h2 : 47 / 64 * (r / 1024) ^ 2 / Nb ≤ 47 / 64 * (r / 1024) ^ 2 :=
      div_le_self (by positivity) hNb
    have e1 : (5 * r / 4) ^ 2 = 25 / 16 * r ^ 2 := by ring
    have e2 : (r / 1024) ^ 2 = r ^ 2 / 1048576 := by ring
    rw [ht₃]
    nlinarith [nlS_nonneg dw (r / 64)]
  have ht₃ge : ts ≤ t₃ := by
    rw [ht₃]
    have : 0 ≤ 47 / 64 / Nb * nlS dw (r / 64) := by
      have := nlS_nonneg dw (r / 64); positivity
    have : 0 ≤ 16384 * (47 / 64 * (r / 1024) ^ 2 / Nb) := by positivity
    linarith
  -- back: choose the schedule
  have hback : ∃ tB : ℝ, Y.2 - 42 / 100 * r ^ 2 ≤ tB ∧
      tB + (r / 1024) ^ 2 * (63 / 64) / Nb ≤ Y.2 ∧
      ∀ k, 0 ≤ k →
        (∀ x ∈ ball (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) (r / 1024 / 8),
          k ≤ v (x, tB)) →
        g ^ (16384 + JY + 1) * g₁ * k ≤ v Y := by
    by_cases hcase : infDist Y.1 Ωᶜ < min κ 1 / 4 * (r / 64) / 4
    · obtain ⟨tB, h1, h2, h3⟩ := back_bdry hκ hW hNb hγ₂ hbd hNb₁ hs h hωs hδ hY hcase
      refine ⟨tB, h1, h2, fun k hk hk0 => le_trans ?_ (h3 k hk hk0)⟩
      have e : γ₁ * (γ₂ ^ (0 + 1) * (γ₂ ^ (0 + 1) * (γ₂ ^ (16384 + 1) * k))) =
          γ₁ * γ₂ ^ (16384 + 3) * k := by ring
      rw [e]
      have q1 : g ^ (16384 + JY + 1) ≤ g ^ (16384 + 3) := by
        apply pow_le_pow_of_le_one hg0.le hg1; omega
      have q2 : g ^ (16384 + 3) ≤ γ₂ ^ (16384 + 3) := pow_min_one_le hγ₂ _
      have q3 : g₁ ≤ γ₁ := min_le_left _ _
      have : g ^ (16384 + JY + 1) * g₁ ≤ γ₁ * γ₂ ^ (16384 + 3) := by
        calc g ^ (16384 + JY + 1) * g₁ ≤ γ₂ ^ (16384 + 3) * γ₁ := by
              gcongr
              exact q1.trans q2
          _ = γ₁ * γ₂ ^ (16384 + 3) := by ring
      exact mul_le_mul_of_nonneg_right this hk
    · push Not at hcase
      obtain ⟨tB, h1, h2, h3⟩ := back_int hW hNb hγ₂ hs h hY
      refine ⟨tB, h1, h2, fun k hk hk0 => le_trans ?_ (h3 k hk hk0)⟩
      -- the exponent along the normal line is at most `JY`
      have hJ : ⌈45 * |Real.log (infDist Y.1 Ωᶜ / (r / 64))|⌉₊ + 1 ≤ JY := by
        rw [hJY]
        have hdY0 : 0 < infDist Y.1 Ωᶜ := lt_of_lt_of_le (by positivity) hcase
        have hdYr : infDist Y.1 Ωᶜ ≤ r := by
          have : X₀.1 ∈ Ωᶜ := fun h' => by
            have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
          have := infDist_le_dist_of_mem (x := Y.1) this
          rw [dist_eq_norm] at this
          have := hY.1.2; rw [mem_ball, dist_eq_norm] at this
          linarith
        have hlog : |Real.log (infDist Y.1 Ωᶜ / (r / 64))| ≤ Real.log (max (4 / θ) 64) := by
          have hq0 : 0 < infDist Y.1 Ωᶜ / (r / 64) := by positivity
          rw [abs_le]
          constructor
          · -- `log(d/H) ≥ log(θ/4) = −log(4/θ)`
            have h1 : θ / 4 ≤ infDist Y.1 Ωᶜ / (r / 64) := by
              rw [le_div_iff₀ (by positivity)]
              have e : θ / 4 * (r / 64) = min κ 1 / 4 * (r / 64) / 4 := by rw [hθ]; ring
              linarith
            have h2 : Real.log (θ / 4) ≤ Real.log (infDist Y.1 Ωᶜ / (r / 64)) :=
              Real.log_le_log (by positivity) h1
            have h3 : Real.log (θ / 4) = -Real.log (4 / θ) := by
              rw [← Real.log_inv, inv_div]
            have h4 : Real.log (4 / θ) ≤ Real.log (max (4 / θ) 64) :=
              Real.log_le_log (by positivity) (le_max_left _ _)
            linarith
          · have h1 : infDist Y.1 Ωᶜ / (r / 64) ≤ 64 := by
              rw [div_le_iff₀ (by positivity)]; linarith
            exact (Real.log_le_log hq0 h1).trans
              (Real.log_le_log (by norm_num) (le_max_right _ _))
        have : ⌈45 * |Real.log (infDist Y.1 Ωᶜ / (r / 64))|⌉₊ ≤
            ⌈45 * Real.log (max (4 / θ) 64)⌉₊ := Nat.ceil_mono (by linarith)
        omega
      have q1 : g ^ (16384 + JY + 1) ≤
          g ^ (16384 + (⌈45 * |Real.log (infDist Y.1 Ωᶜ / (r / 64))|⌉₊ + 1) + 1) := by
        apply pow_le_pow_of_le_one hg0.le hg1; omega
      have q2 := pow_min_one_le hγ₂
        (16384 + (⌈45 * |Real.log (infDist Y.1 Ωᶜ / (r / 64))|⌉₊ + 1) + 1)
      have : g ^ (16384 + JY + 1) * g₁ ≤
          γ₂ ^ (16384 + (⌈45 * |Real.log (infDist Y.1 Ωᶜ / (r / 64))|⌉₊ + 1) + 1) := by
        calc g ^ (16384 + JY + 1) * g₁ ≤ g ^ (16384 + JY + 1) * 1 := by gcongr
          _ ≤ _ := by rw [mul_one]; exact q1.trans q2
      exact mul_le_mul_of_nonneg_right this hk
  obtain ⟨tB, htB1, htB2, htrans⟩ := hback
  -- waiting
  have hYt := hY.2
  have hwait := chain_wait hW hNb hs h (t₃ := t₃) (tB := tB)
    (k := γ₂ ^ (J₁ + 1) * γ₂ ^ 16384 * m) (by positivity)
    (by have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
        rw [e]; linarith)
    (by
      have h1 : 3 * (r / 1024) ^ 2 / Nb ≤ 3 * (r / 1024) ^ 2 := div_le_self (by positivity) hNb
      have e2 : (r / 1024) ^ 2 = r ^ 2 / 1048576 := by ring
      linarith [hYt.1])
    (by linarith [hYt.2]) hfront
  obtain ⟨W, hWle, hWpos⟩ := hwait
  have hWm' : W ≤ Wm := by
    have h1 : (tB - t₃) * Nb / (63 / 64 * (r / 1024) ^ 2) ≤ 4 * Nb * (64 / 63) * 1048576 := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : tB - t₃ ≤ 4 * r ^ 2 := by
        have : 0 ≤ (r / 1024) ^ 2 * (63 / 64) / Nb := by positivity
        linarith [hYt.2]
      have e2 : (r / 1024) ^ 2 = r ^ 2 / 1048576 := by ring
      rw [e2]
      have : (tB - t₃) * Nb ≤ 4 * r ^ 2 * Nb := mul_le_mul_of_nonneg_right h2 hNb0.le
      nlinarith
    have h3 : (W : ℝ) ≤ ⌈4 * Nb * (64 / 63) * 1048576⌉₊ + 1 := by
      have := Nat.le_ceil (4 * Nb * (64 / 63) * 1048576)
      linarith
    rw [hWm]; exact_mod_cast h3
  have hfin := htrans _ (by positivity) hWpos
  -- the constants
  have q1 : g ^ E ≤ g ^ (1 + 16384 + W + (16384 + JY + 1)) := by
    apply pow_le_pow_of_le_one hg0.le hg1; rw [hE]; omega
  have q2 : g ^ (J₁ + 1 + 16384 + W) ≤ γ₂ ^ W * (γ₂ ^ (J₁ + 1) * γ₂ ^ 16384) := by
    have := pow_min_one_le hγ₂ (J₁ + 1 + 16384 + W)
    calc g ^ (J₁ + 1 + 16384 + W) ≤ γ₂ ^ (J₁ + 1 + 16384 + W) := this
      _ = γ₂ ^ W * (γ₂ ^ (J₁ + 1) * γ₂ ^ 16384) := by ring
  calc g ^ E * g₁ * g ^ J₁ * m
      ≤ g ^ (1 + 16384 + W + (16384 + JY + 1)) * g₁ * g ^ J₁ * m := by gcongr
    _ = g ^ (16384 + JY + 1) * g₁ * (g ^ (J₁ + 1 + 16384 + W) * m) := by ring
    _ ≤ g ^ (16384 + JY + 1) * g₁ * (γ₂ ^ W * (γ₂ ^ (J₁ + 1) * γ₂ ^ 16384) * m) := by
        gcongr
    _ = g ^ (16384 + JY + 1) * g₁ * (γ₂ ^ W * (γ₂ ^ (J₁ + 1) * γ₂ ^ 16384 * m)) := by ring
    _ ≤ v Y := hfin

/-- **Positivity transfer** from a ball `B(w, ρ₀/8)`, `d_w/16 ≤ 4^{L_g} ρ₀`. -/
theorem p36_pt (hN : 0 < n) {κ lam Λ : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hΛ : 0 ≤ Λ) :
    ∃ g g' c₀ : ℝ, 0 < g ∧ g ≤ 1 ∧ 0 < g' ∧ g' ≤ 1 ∧ 0 < c₀ ∧
      ∀ (Ω : Set 𝔼) (ω : ℝ → ℝ) (r r₀ K L δω : ℝ) (X₀ : 𝔼 × ℝ)
        (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b p : 𝔼 × ℝ → 𝔼) (c p0 v : 𝔼 × ℝ → ℝ),
      P36Scale Ω r₀ K L r X₀.1 → P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v →
      (∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32) → r / 16 < δω →
      ∀ (w : 𝔼) (ts m ρ₀ : ℝ) (Lg : ℕ), w ∈ Ω → ‖w - X₀.1‖ ≤ 5 * r / 4 →
      X₀.2 - 4 * r ^ 2 ≤ ts → ts + (infDist w Ωᶜ / 16) ^ 2 ≤ X₀.2 - 19 / 10 * r ^ 2 →
      0 ≤ m → infDist w Ωᶜ / 16 ≤ ρ₀ * 4 ^ Lg →
      (∀ x ∈ ball w (ρ₀ / 8), m ≤ v (x, ts)) →
      ∀ Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2,
        c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (g' ^ Lg * m) ≤ v Y := by
  obtain ⟨g, c₀, hg0, hg1, hc₀, hpt⟩ := p36_pt₀ hN hκ hlam hΛ
  obtain ⟨Nb, hNb, γ₂, hγ₂, hW⟩ := p36_walk hN hlam hΛ
  refine ⟨g, min γ₂ 1, c₀, hg0, hg1, lt_min hγ₂ one_pos, min_le_right _ _, hc₀, ?_⟩
  intro Ω ω r r₀ K L δω X₀ a b p c p0 v hs h hωs hδ w ts m ρ₀ Lg hw hwx hts0 hts1 hm hLg h0 Y hY
  have hr := hs.hr
  have hr2 : 0 < r ^ 2 := by positivity
  have hdw : infDist w Ωᶜ ≤ 5 * r / 4 := by
    have : X₀.1 ∈ Ωᶜ := fun h' => by
      have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
    have := infDist_le_dist_of_mem (x := w) this
    rw [dist_eq_norm] at this; linarith
  have hd16 : (infDist w Ωᶜ / 16) ^ 2 ≤ r ^ 2 := by
    have h0' : 0 ≤ infDist w Ωᶜ := infDist_nonneg
    have : infDist w Ωᶜ / 16 ≤ r := by linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  obtain ⟨t', ht'1, ht'2, hpos⟩ := chain_grow hW hNb hs h hw hwx hLg hm
    (by have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
        rw [e]; linarith)
    (by linarith) h0
  have hfin := hpt Ω ω r r₀ K L δω X₀ a b p c p0 v hs h hωs hδ w t' (γ₂ ^ Lg * m) hw hwx
    (by linarith) (by linarith) (by positivity) hpos Y hY
  have hq : min γ₂ 1 ^ Lg * m ≤ γ₂ ^ Lg * m := mul_le_mul_of_nonneg_right (pow_min_one_le hγ₂ Lg) hm
  calc c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (min γ₂ 1 ^ Lg * m)
      ≤ c₀ * g ^ ⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ * (γ₂ ^ Lg * m) := by gcongr
    _ ≤ v Y := hfin

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
