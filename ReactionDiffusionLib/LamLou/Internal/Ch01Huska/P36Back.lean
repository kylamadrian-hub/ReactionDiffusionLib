/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Chain
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Harnack chains from the hub to a point (internal)

With `H = r/64`, `ρ_L = r/1024`, the hub `z* = x₀ + H ν(x₀)` and a point
`Y = (y, t_Y) ∈ Q_r(X₀)` with foot `x_Y` and `d_Y = dist(y, Ωᶜ)`:

* `back_int` (`d_Y ≥ θH/4`): along a segment of the slab from `z*` to `x_Y + H ν(x_Y)`, along the
  normal line of `x_Y` down (or up) to `y`, and one last step centred at `y`;
* `back_bdry` (`d_Y < θH/4`): along the segment, two growth steps at `x_Y + H ν(x_Y)` and one
  boundary step (`p36_bdry`) at `x_Y` with scale `H`, whose cap `Ω̄ ∩ B(x_Y, θH/4)` contains `y`.

Each schedule is backward from `t_Y` (every time window ends at the start of the next step and
the last one at `t_Y`), and starts at a time `t_B ∈ [t_Y − 0.42 r², t_Y]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.back_int`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bdry_tail`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.back_bdry`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The foot of a point of `Ω ∩ B(x₀, r)`: `x_Y ∈ ∂Ω ∩ B̄(x₀, 2r)`, `d_Y ≤ ‖y − x₀‖ < r`. -/
theorem P36Scale.foot_near {Ω : Set 𝔼} {r₀ K L r : ℝ} {x₀ : 𝔼}
    (hs : P36Scale Ω r₀ K L r x₀) {y : 𝔼} (hy : y ∈ Ω) (hyr : ‖y - x₀‖ < r) :
    ∃ xy ∈ frontier Ω, y = xy + infDist y Ωᶜ • inwardUnitNormal Ω xy ∧
      ball y (infDist y Ωᶜ) ⊆ Ω ∩ ball x₀ (2 * r) ∧ 0 < infDist y Ωᶜ ∧ infDist y Ωᶜ < r ∧
      ‖xy - x₀‖ ≤ 2 * r := by
  obtain ⟨xy, hxy, he, hb, hd⟩ := hs.foot hy
  set d := infDist y Ωᶜ with hddef
  obtain ⟨hν1, -, -, -⟩ := hs.htrap xy hxy
  have hdx : d ≤ ‖y - x₀‖ := by
    have : x₀ ∈ Ωᶜ := fun h' => by
      have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
    have := infDist_le_dist_of_mem (x := y) this
    rwa [dist_eq_norm] at this
  refine ⟨xy, hxy, he, fun u hu => ⟨hb hu, ?_⟩, hd, hdx.trans_lt hyr, ?_⟩
  · rw [mem_ball, dist_eq_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u y x₀
    linarith
  · have e : xy - x₀ = (y - x₀) - d • inwardUnitNormal Ω xy := by
      rw [he]; abel
    rw [e]
    calc _ ≤ ‖y - x₀‖ + ‖d • inwardUnitNormal Ω xy‖ := norm_sub_le _ _
      _ = ‖y - x₀‖ + d := by rw [norm_smul, hν1, Real.norm_of_nonneg hd.le, mul_one]
      _ ≤ 2 * r := by linarith

/-- **From the hub to an interior point** (`d_Y ≥ θH/4` not needed for the chain itself). -/
theorem back_int {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    (hγ₂ : 0 < γ₂) {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {Y : 𝔼 × ℝ} (hY : Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2) :
    ∃ tB : ℝ, Y.2 - 42 / 100 * r ^ 2 ≤ tB ∧ tB + (r / 1024) ^ 2 * (63 / 64) / Nb ≤ Y.2 ∧
      ∀ k, 0 ≤ k →
        (∀ x ∈ ball (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) (r / 1024 / 8),
          k ≤ v (x, tB)) →
        γ₂ ^ (16384 + (⌈45 * |Real.log (infDist Y.1 Ωᶜ / (r / 64))|⌉₊ + 1) + 1) * k ≤ v Y := by
  obtain ⟨y, tY⟩ := Y
  obtain ⟨⟨hyΩ, hyr⟩, htY0, htY1⟩ := hY
  simp only at hyΩ hyr htY0 htY1 ⊢
  rw [mem_ball, dist_eq_norm] at hyr
  have hr := hs.hr
  have hNb0 : 0 < Nb := by linarith
  obtain ⟨xy, hxy, hye, hyb, hd, hdr, hxyx⟩ := hs.foot_near hyΩ hyr
  set d := infDist y Ωᶜ with hddef
  set ν := inwardUnitNormal Ω xy with hν
  obtain ⟨hν1, -, -, -⟩ := hs.htrap xy hxy
  set H : ℝ := r / 64 with hH
  have hH0 : 0 < H := by positivity
  set ρL : ℝ := r / 1024 with hρL
  set ρy : ℝ := d / 16 with hρy
  set tsy : ℝ := tY - ρy ^ 2 * (63 / 64) / Nb with htsy
  set tn : ℝ := tsy - 63 / 64 / Nb * nlS H d with htn
  set tB : ℝ := tn - 16384 * (63 / 64 * ρL ^ 2 / Nb) with htB
  have hnS := nlS_le hH0 hd
  have hnS0 := nlS_nonneg H d
  have hnSge : ρL ^ 2 ≤ nlS H d := by
    have := nlS_ge H d; rw [hH] at this; convert this using 2; ring
  have hmax : max H d ≤ r := max_le (by linarith) hdr.le
  have hmax2 : max H d ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (le_max_of_le_left hH0.le) hmax 2
  -- time bounds
  have hdiv : ∀ x : ℝ, 0 ≤ x → x / Nb ≤ x := fun x hx => div_le_self hx hNb
  have hT1 : tY - tB ≤ 42 / 100 * r ^ 2 := by
    have e : tY - tB = ρy ^ 2 * (63 / 64) / Nb + 63 / 64 / Nb * nlS H d +
        16384 * (63 / 64 * ρL ^ 2 / Nb) := by rw [htB, htn, htsy]; ring
    rw [e]
    have h1 : ρy ^ 2 * (63 / 64) / Nb ≤ r ^ 2 / 256 := by
      refine (hdiv _ (by positivity)).trans ?_
      have : ρy ^ 2 ≤ (r / 16) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have e : (r / 16) ^ 2 = r ^ 2 / 256 := by ring
      have : ρy ^ 2 * (63 / 64) ≤ ρy ^ 2 := by have := sq_nonneg ρy; linarith
      linarith
    have h2 : 63 / 64 / Nb * nlS H d ≤ 100 * r ^ 2 / 256 := by
      rw [div_mul_eq_mul_div]; refine (hdiv _ (by positivity)).trans ?_
      have : 63 / 64 * nlS H d ≤ nlS H d := by linarith
      linarith
    have h3 : 16384 * (63 / 64 * ρL ^ 2 / Nb) ≤ r ^ 2 / 64 := by
      have := hdiv (63 / 64 * ρL ^ 2) (by positivity)
      have e : ρL ^ 2 = r ^ 2 / 1048576 := by rw [hρL]; ring
      rw [e] at this ⊢; linarith
    linarith
  refine ⟨tB, by linarith, ?_, ?_⟩
  · have e : tB + ρL ^ 2 * (63 / 64) / Nb ≤ tsy := by
      have h1 : 63 / 64 / Nb * ρL ^ 2 ≤ 63 / 64 / Nb * nlS H d :=
        mul_le_mul_of_nonneg_left hnSge (by positivity)
      have h2 : 0 ≤ 16384 * (63 / 64 * ρL ^ 2 / Nb) := by positivity
      have e2 : ρL ^ 2 * (63 / 64) / Nb = 63 / 64 / Nb * ρL ^ 2 := by ring
      rw [htB, htn, e2]; linarith
    have : 0 ≤ ρy ^ 2 * (63 / 64) / Nb := by positivity
    linarith
  intro k hk h0
  have hc' := hs.normal_slab hxy (by linarith)
  have hB := hs.hub_slab
  have hdist : ‖(xy + H • ν) - (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1)‖ ≤ 6 * r := by
    calc _ ≤ ‖(xy + H • ν) - X₀.1‖ + ‖(X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) - X₀.1‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
          exact dist_triangle_right _ _ _
      _ ≤ 6 * r := by linarith [hc'.2, hB.2]
  have hr2 : 0 < r ^ 2 := by positivity
  have htB0 : X₀.2 - (4 * r) ^ 2 < tB := by
    have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
    rw [e]; linarith
  -- the segment from the hub
  have hseg := chain_seg hW hNb hs h hB.1 hB.2 hc'.1 hc'.2 (Ls := 16384) (by norm_num)
    (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
    (by norm_num : (47 : ℝ) / 64 ≤ 63 / 64) le_rfl hk htB0
    (by
      have e : tB + ((16384 : ℕ) : ℝ) * (63 / 64 * (r / 1024) ^ 2 / Nb) = tn := by
        rw [htB]; push_cast; ring
      rw [e]
      have h1 : 63 / 64 / Nb * ρL ^ 2 ≤ 63 / 64 / Nb * nlS H d :=
        mul_le_mul_of_nonneg_left hnSge (by positivity)
      have e2 : (r / 1024) ^ 2 * (63 / 64) / Nb = 63 / 64 / Nb * ρL ^ 2 := by rw [hρL]; ring
      have : 0 ≤ ρy ^ 2 * (63 / 64) / Nb := by positivity
      rw [e2, htn, htsy]; linarith)
    h0
  have htn' : tB + ((16384 : ℕ) : ℝ) * (63 / 64 * (r / 1024) ^ 2 / Nb) = tn := by
    rw [htB]; push_cast; ring
  -- the normal line from height `H` to height `d`
  have hnl := nl_phase_back hW hNb h hν1 hH0 hd (hmax.trans hs.hr1 |>.trans (by norm_num))
    (t₁ := tn)
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (lt_min hH0 hd) ht.1
      by_cases htd : t ≤ d
      · have h1 : ball (xy + t • ν) t ⊆ ball y d := by
          rw [hye]; exact ball_add_smul_subset hν1 htd
        exact fun u hu => ⟨(hyb (h1 hu)).1,
          (ball_subset_ball (by linarith)) (hyb (h1 hu)).2⟩
      · push Not at htd
        have htH : t ≤ H := by
          have := ht.2
          rcases le_total H d with h' | h'
          · rw [max_eq_right h'] at this; linarith
          · rw [max_eq_left h'] at this; exact this
        exact hs.nl_ball hxy (by linarith) ht0 htH)
    (mul_nonneg (pow_nonneg hγ₂.le _) hk)
    (by
      rw [← htn']
      have : (0 : ℝ) ≤ ((16384 : ℕ) : ℝ) * (63 / 64 * (r / 1024) ^ 2 / Nb) := by positivity
      linarith)
    (by
      rw [htn, htsy]
      have : tY - ρy ^ 2 * (63 / 64) / Nb - 63 / 64 / Nb * nlS H d + 63 / 64 / Nb * nlS H d +
          (d / 16) ^ 2 * (63 / 64) / Nb = tY := by rw [hρy]; ring
      linarith)
    (by
      intro x hx
      have := hseg.1 x (by convert hx using 2; rw [hH]; ring)
      rwa [htn'] at this)
  -- the last step at `y`
  have hlast := hW Ω κ ω r X₀ a b p c p0 v h (fun _ => y) (fun _ => ρy) (fun _ => tsy) 0
    (γ₂ ^ (⌈45 * |Real.log (d / H)|⌉₊ + 1) * (γ₂ ^ 16384 * k)) (by positivity)
    (fun _ _ => ⟨by positivity, by
      have : d ≤ 16 := by linarith [hs.hr1]
      rw [hρy]; linarith⟩)
    (fun _ _ => (closedBall_subset_ball (by rw [hρy]; linarith)).trans
      (hyb.trans inter_subset_left))
    (fun _ _ => (ball_subset_ball (by rw [hρy]; linarith)).trans
      ((hyb.trans inter_subset_right).trans (ball_subset_ball (by linarith))))
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i hi => absurd hi (Nat.not_lt_zero _))
    (by
      have : tY - 42 / 100 * r ^ 2 ≤ tsy := by
        have : 0 ≤ 63 / 64 / Nb * nlS H d := by positivity
        have : 0 ≤ 16384 * (63 / 64 * ρL ^ 2 / Nb) := by positivity
        linarith
      have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
      rw [e]; linarith)
    (fun _ _ => by simp only [htsy]; linarith)
    (by
      intro x hx
      have := hnl x (by
        rw [← hye]; convert hx using 2)
      rwa [show tn + 63 / 64 / Nb * nlS H d = tsy by rw [htn]; ring] at this)
  have hfin := hlast.2 y (mem_closedBall_self (by positivity)) tY (by
    constructor
    · have : ρy ^ 2 * (47 / 64) / Nb ≤ ρy ^ 2 * (63 / 64) / Nb := by
        apply div_le_div_of_nonneg_right _ hNb0.le; nlinarith [sq_nonneg ρy]
      simp only [htsy]; linarith
    · simp only [htsy]; linarith)
  calc _ = γ₂ ^ (0 + 1) * (γ₂ ^ (⌈45 * |Real.log (d / H)|⌉₊ + 1) * (γ₂ ^ 16384 * k)) := by
        ring
    _ ≤ _ := hfin

/-- `bepRho κ H ≤ (1 + 1/64) H`. -/
theorem bepRho_le {κ H : ℝ} (hκ : 0 < κ) (hH : 0 ≤ H) : bepRho κ H ≤ (1 + 1 / 64) * H := by
  unfold bepRho
  have h1 : min κ 1 / 4 ≤ 1 / 4 := by have := min_le_right κ 1; linarith
  have h0 : 0 ≤ min κ 1 / 4 := by have := lt_min hκ one_pos; positivity
  have : (min κ 1 / 4) ^ 2 ≤ (1 / 4) ^ 2 := pow_le_pow_left₀ h0 h1 2
  nlinarith

/-- The delay of the boundary tail: two growth steps and one boundary step. -/
@[expose] def bdryDelay (κ r Nb Nb₁ : ℝ) : ℝ :=
  bepRho κ (r / 64) ^ 2 * (63 / 64) / Nb₁ + (9 * (r / 64) / 20) ^ 2 * (63 / 64) / Nb +
    (r / 64 / 4) ^ 2 * (63 / 64) / Nb

theorem bdryDelay_nonneg (κ r : ℝ) {Nb Nb₁ : ℝ} (hNb : 0 < Nb) (hNb₁ : 0 < Nb₁) :
    0 ≤ bdryDelay κ r Nb Nb₁ := by
  unfold bdryDelay; positivity

theorem bdryDelay_le {κ r Nb Nb₁ : ℝ} (hκ : 0 < κ) (hr : 0 < r) (hNb : 1 ≤ Nb) (hNb₁ : 1 ≤ Nb₁) :
    bdryDelay κ r Nb Nb₁ ≤ r ^ 2 / 512 := by
  unfold bdryDelay
  have hH : 0 ≤ r / 64 := by positivity
  have hρ := bepRho_le hκ hH
  have hρ0 : 0 ≤ bepRho κ (r / 64) := by unfold bepRho; positivity
  have h1 : bepRho κ (r / 64) ^ 2 ≤ (2 * (r / 64)) ^ 2 := pow_le_pow_left₀ hρ0 (by linarith) 2
  have d1 : bepRho κ (r / 64) ^ 2 * (63 / 64) / Nb₁ ≤ bepRho κ (r / 64) ^ 2 * (63 / 64) :=
    div_le_self (by positivity) hNb₁
  have d2 : (9 * (r / 64) / 20) ^ 2 * (63 / 64) / Nb ≤ (9 * (r / 64) / 20) ^ 2 * (63 / 64) :=
    div_le_self (by positivity) hNb
  have d3 : (r / 64 / 4) ^ 2 * (63 / 64) / Nb ≤ (r / 64 / 4) ^ 2 * (63 / 64) :=
    div_le_self (by positivity) hNb
  nlinarith [sq_nonneg r]

/-- **The boundary tail**: two growth steps at `x_Y + H ν(x_Y)` and one boundary step. -/
theorem bdry_tail {κ lam Λ Nb γ₂ Nb₁ γ₁ : ℝ} (hκ : 0 < κ) (hW : @P36WalkProp n lam Λ Nb γ₂)
    (hNb : 1 ≤ Nb) (hγ₂ : 0 < γ₂) (hbd : @P36BdryProp n κ lam Λ Nb₁ γ₁) (hNb₁ : 1 ≤ Nb₁)
    {Ω : Set 𝔼} {ω : ℝ → ℝ} {r r₀ K L δω : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    (hωs : ∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32) (hδ : r / 16 < δω)
    {xy y : 𝔼} {tY : ℝ} (hxy : xy ∈ frontier Ω) (hxyx : ‖xy - X₀.1‖ ≤ 2 * r) (hyΩ : y ∈ Ω)
    (hyx : ‖y - xy‖ < min κ 1 / 4 * (r / 64) / 4) (htY0 : X₀.2 - r ^ 2 < tY)
    (htY1 : tY < X₀.2) {m : ℝ} (hm : 0 ≤ m)
    (h0 : ∀ x ∈ closedBall (xy + (r / 64) • inwardUnitNormal Ω xy) (r / 1024 / 2),
      m ≤ v (x, tY - bdryDelay κ r Nb Nb₁)) :
    γ₁ * (γ₂ ^ (0 + 1) * (γ₂ ^ (0 + 1) * m)) ≤ v (y, tY) := by
  have hr := hs.hr
  have hr1 := hs.hr1
  have hNb0 : 0 < Nb := by linarith
  have hNb₁0 : 0 < Nb₁ := by linarith
  set H : ℝ := r / 64 with hH
  have hH0 : 0 < H := by positivity
  set c' : 𝔼 := xy + H • inwardUnitNormal Ω xy with hc'
  have hcball : ball c' H ⊆ Ω ∩ ball X₀.1 (4 * r) := hs.nl_ball hxy (by linarith) hH0 le_rfl
  have hc'slab := hs.normal_slab hxy (by linarith)
  set ρH : ℝ := bepRho κ H with hρH
  have hρH0 : 0 ≤ ρH := by rw [hρH, bepRho]; positivity
  have hρHle := bepRho_le hκ hH0.le
  rw [← hρH] at hρHle
  set ρ0 : ℝ := H / 4 with hρ0
  set ρ1 : ℝ := 9 * H / 20 with hρ1
  set tF : ℝ := tY - ρH ^ 2 * (63 / 64) / Nb₁ with htF
  set ts1 : ℝ := tF - ρ1 ^ 2 * (63 / 64) / Nb with hts1
  set ts0 : ℝ := ts1 - ρ0 ^ 2 * (63 / 64) / Nb with hts0
  have hts0e : ts0 = tY - bdryDelay κ r Nb Nb₁ := by
    rw [hts0, hts1, htF, hρ0, hρ1, hρH, hH, bdryDelay]; ring
  have hdel := bdryDelay_le hκ hr hNb hNb₁
  have hdel0 := bdryDelay_nonneg κ r hNb0 hNb₁0
  clear_value ts0 ts1 tF ρ1 ρ0 ρH
  have hr2 : 0 < r ^ 2 := by positivity
  have hp1 : 0 ≤ ρH ^ 2 * (63 / 64) / Nb₁ := by positivity
  have hp2 : 0 ≤ ρ1 ^ 2 * (63 / 64) / Nb := by positivity
  have hp3 : 0 ≤ ρ0 ^ 2 * (63 / 64) / Nb := by positivity
  have hρ00 : 0 < ρ0 := by rw [hρ0]; positivity
  have hρ10 : 0 < ρ1 := by rw [hρ1]; positivity
  have hts0lo : X₀.2 - (4 * r) ^ 2 < ts0 := by
    have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
    rw [e, hts0e]; linarith
  -- one growth step at `c'`
  have hstepc : ∀ (ρ ts m : ℝ), 0 < ρ → ρ ≤ 9 * H / 20 → 0 ≤ m →
      X₀.2 - (4 * r) ^ 2 < ts → ts + ρ ^ 2 * (63 / 64) / Nb < X₀.2 →
      (∀ x ∈ ball c' (ρ / 8), m ≤ v (x, ts)) →
      ∀ x ∈ closedBall c' (ρ / 2),
        ∀ s ∈ Icc (ts + ρ ^ 2 * (47 / 64) / Nb) (ts + ρ ^ 2 * (63 / 64) / Nb),
          γ₂ ^ (0 + 1) * m ≤ v (x, s) := by
    intro ρ ts m hρ hρH' hm hts hte h0'
    exact (hW Ω κ ω r X₀ a b p c p0 v h (fun _ => c') (fun _ => ρ) (fun _ => ts) 0 m hm
      (fun _ _ => ⟨hρ, by linarith⟩)
      (fun _ _ => (closedBall_subset_ball (by linarith)).trans (hcball.trans inter_subset_left))
      (fun _ _ => (ball_subset_ball (by linarith)).trans (hcball.trans inter_subset_right))
      (fun i hi => absurd hi (Nat.not_lt_zero _)) (fun i hi => absurd hi (Nat.not_lt_zero _))
      hts (fun _ _ => hte) h0').2
  have hw0 : ρ0 ^ 2 * (47 / 64) / Nb ≤ ρ0 ^ 2 * (63 / 64) / Nb :=
    div_le_div_of_nonneg_right
      (show ρ0 ^ 2 * (47 / 64) ≤ ρ0 ^ 2 * (63 / 64) by have := sq_nonneg ρ0; linarith) hNb0.le
  have hw1 : ρ1 ^ 2 * (47 / 64) / Nb ≤ ρ1 ^ 2 * (63 / 64) / Nb :=
    div_le_div_of_nonneg_right
      (show ρ1 ^ 2 * (47 / 64) ≤ ρ1 ^ 2 * (63 / 64) by have := sq_nonneg ρ1; linarith) hNb0.le
  have hts1e : ts0 + ρ0 ^ 2 * (63 / 64) / Nb = ts1 := by rw [hts0]; ring
  have htF1 : ts1 + ρ1 ^ 2 * (63 / 64) / Nb = tF := by rw [hts1]; ring
  have htFY : tF + ρH ^ 2 * (63 / 64) / Nb₁ = tY := by rw [htF]; ring
  have hg0 := hstepc ρ0 ts0 m hρ00 (by rw [hρ0]; linarith) hm hts0lo (by linarith)
    (fun x hx => by
      have := h0 x (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
        rw [hρ0]; linarith)) hx)
      rwa [← hts0e] at this)
  have hg1 := hstepc ρ1 ts1 (γ₂ ^ (0 + 1) * m) hρ10 (by rw [hρ1]) (by positivity)
    (by linarith) (by linarith)
    (fun x hx => hg0 x (ball_subset_closedBall.trans (closedBall_subset_closedBall (by
      rw [hρ0, hρ1]; linarith)) hx) ts1 ⟨by linarith, by linarith⟩)
  -- the boundary step
  have hθ1 : min κ 1 / 4 ≤ 1 / 4 := by have := min_le_right κ 1; linarith
  have hθH : 2 * (min κ 1 / 4) * H ≤ H / 2 := by
    have := mul_le_mul_of_nonneg_right hθ1 hH0.le; linarith
  have hzB : ball c' (2 * bepRho κ H) ⊆ ball X₀.1 (4 * r) := by
    intro u hu
    rw [← hρH, mem_ball, dist_eq_norm] at hu
    rw [mem_ball, dist_eq_norm]
    have := norm_sub_le_norm_sub_add_norm_sub u c' X₀.1
    linarith [hc'slab.2]
  have hcapB : closedBall xy (2 * (min κ 1 / 4) * H) ⊆ closedBall X₀.1 (4 * r) := by
    intro u hu
    rw [mem_closedBall, dist_eq_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u xy X₀.1
    linarith
  have hrr : r ^ 2 ≤ r := pow_le_of_le_one hr.le hr1 (by norm_num)
  have hρH2' : ρH ^ 2 * (63 / 64) / Nb₁ ≤ r / 1024 := by
    refine (div_le_self (mul_nonneg (sq_nonneg ρH) (by norm_num)) hNb₁).trans ?_
    have h1 : ρH ^ 2 ≤ (2 * H) ^ 2 := pow_le_pow_left₀ hρH0 (by linarith) 2
    have e : (2 * H) ^ 2 = r ^ 2 / 1024 := by rw [hH]; ring
    have := sq_nonneg ρH
    linarith
  have ht0F : X₀.2 - (4 * r) ^ 2 < tF := by
    have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
    rw [e]; linarith
  have htTF : tF + bepRho κ H ^ 2 * (63 / 64) / Nb₁ < X₀.2 := by rw [← hρH, htFY]; exact htY1
  have hθδ : 2 * (min κ 1 / 4) * H < δω := by linarith
  have hTδ : bepRho κ H ^ 2 * (63 / 64) / Nb₁ < δω := by rw [← hρH]; linarith
  have hinit : ∀ x ∈ closure (Ω ∩ ball (xy + H • inwardUnitNormal Ω xy) (2 * bepRho κ H)),
      ‖x - (xy + H • inwardUnitNormal Ω xy)‖ < bepRho κ H / 8 →
        γ₂ ^ (0 + 1) * (γ₂ ^ (0 + 1) * m) ≤ v (x, tF) := by
    intro x _ hxc
    rw [← hρH] at hxc
    have hx1 : x ∈ closedBall c' (ρ1 / 2) := by
      rw [mem_closedBall, dist_eq_norm, hρ1]; linarith
    exact hg1 x hx1 tF ⟨by linarith, by linarith⟩
  have hwin : tY ∈ Icc (tF + bepRho κ H ^ 2 * (63 / 64 - bepEta κ / 2) / Nb₁)
      (tF + bepRho κ H ^ 2 * (63 / 64) / Nb₁) := by
    rw [← hρH]
    have hη0 : 0 ≤ bepEta κ := by unfold bepEta; positivity
    have : ρH ^ 2 * (63 / 64 - bepEta κ / 2) / Nb₁ ≤ ρH ^ 2 * (63 / 64) / Nb₁ :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (sub_le_self _ (div_nonneg hη0 (by norm_num : (0 : ℝ) ≤ 2))) (sq_nonneg ρH)) hNb₁0.le
    constructor <;> linarith
  have hHK : H * K ≤ 1 / 4 := by have := hs.hKr; rw [hH]; linarith
  exact hbd Ω ω r X₀ a b p c p0 v h r₀ K δω
    (fun z hz => ⟨(hs.htrap z hz).1, (hs.htrap z hz).2.1, (hs.htrap z hz).2.2.1⟩) hωs xy H tF
    _ hxy hH0 (by linarith) hHK (by linarith [hs.hrr₀]) (by positivity) hzB hcapB ht0F htTF
    hθδ hTδ hinit y (subset_closure hyΩ) hyx tY hwin

/-- **From the hub to a point near the boundary** (`d_Y < θH/4`). -/
theorem back_bdry {κ lam Λ Nb γ₂ Nb₁ γ₁ : ℝ} (hκ : 0 < κ) (hW : @P36WalkProp n lam Λ Nb γ₂)
    (hNb : 1 ≤ Nb) (hγ₂ : 0 < γ₂) (hbd : @P36BdryProp n κ lam Λ Nb₁ γ₁) (hNb₁ : 1 ≤ Nb₁)
    {Ω : Set 𝔼} {ω : ℝ → ℝ} {r r₀ K L δω : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    (hωs : ∀ d, 0 < d → d < δω → ω d < κ * min κ 1 / 32) (hδ : r / 16 < δω)
    {Y : 𝔼 × ℝ} (hY : Y ∈ (Ω ∩ ball X₀.1 r) ×ˢ Ioo (X₀.2 - r ^ 2) X₀.2)
    (hdY : infDist Y.1 Ωᶜ < min κ 1 / 4 * (r / 64) / 4) :
    ∃ tB : ℝ, Y.2 - 42 / 100 * r ^ 2 ≤ tB ∧ tB + (r / 1024) ^ 2 * (63 / 64) / Nb ≤ Y.2 ∧
      ∀ k, 0 ≤ k →
        (∀ x ∈ ball (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) (r / 1024 / 8),
          k ≤ v (x, tB)) →
        γ₁ * (γ₂ ^ (0 + 1) * (γ₂ ^ (0 + 1) * (γ₂ ^ (16384 + 1) * k))) ≤ v Y := by
  obtain ⟨y, tY⟩ := Y
  obtain ⟨⟨hyΩ, hyr⟩, htY0, htY1⟩ := hY
  simp only at hyΩ hyr htY0 htY1 hdY ⊢
  rw [mem_ball, dist_eq_norm] at hyr
  have hr := hs.hr
  have hNb0 : 0 < Nb := by linarith
  have hNb₁0 : 0 < Nb₁ := by linarith
  obtain ⟨xy, hxy, hye, hyb, hd, hdr, hxyx⟩ := hs.foot_near hyΩ hyr
  set d := infDist y Ωᶜ with hddef
  obtain ⟨hν1, -, -, -⟩ := hs.htrap xy hxy
  set ρL : ℝ := r / 1024 with hρL
  set ts0 : ℝ := tY - bdryDelay κ r Nb Nb₁ with hts0
  set tL2 : ℝ := ts0 - ρL ^ 2 * (63 / 64) / Nb with htL2
  set tB : ℝ := tL2 - 16384 * (63 / 64 * ρL ^ 2 / Nb) with htB
  have hdel := bdryDelay_le hκ hr hNb hNb₁
  have hdel0 := bdryDelay_nonneg κ r hNb0 hNb₁0
  clear_value tB tL2 ts0
  have hr2 : 0 < r ^ 2 := by positivity
  have hρL2 : ρL ^ 2 = r ^ 2 / 1048576 := by rw [hρL]; ring
  have hp4 : 0 ≤ ρL ^ 2 * (63 / 64) / Nb := by positivity
  have hp5 : 0 ≤ 16384 * (63 / 64 * ρL ^ 2 / Nb) := by positivity
  have h4 : ρL ^ 2 * (63 / 64) / Nb ≤ ρL ^ 2 * (63 / 64) :=
    div_le_self (by positivity) hNb
  have h5 : 63 / 64 * ρL ^ 2 / Nb ≤ 63 / 64 * ρL ^ 2 := div_le_self (by positivity) hNb
  have hT1 : tY - tB ≤ 42 / 100 * r ^ 2 := by
    have e : tY - tB = bdryDelay κ r Nb Nb₁ + ρL ^ 2 * (63 / 64) / Nb +
        16384 * (63 / 64 * ρL ^ 2 / Nb) := by rw [htB, htL2, hts0]; ring
    rw [e]
    have h5' : 16384 * (63 / 64 * ρL ^ 2 / Nb) ≤ 16384 * (63 / 64 * ρL ^ 2) :=
      mul_le_mul_of_nonneg_left h5 (by norm_num)
    linarith
  refine ⟨tB, by linarith, by rw [htB, htL2, hts0]; linarith, ?_⟩
  intro k hk h0
  have hc'slab := hs.normal_slab hxy (by linarith)
  have hB := hs.hub_slab
  have hdist : ‖(xy + (r / 64) • inwardUnitNormal Ω xy) -
      (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1)‖ ≤ 6 * r := by
    calc _ ≤ ‖(xy + (r / 64) • inwardUnitNormal Ω xy) - X₀.1‖ +
          ‖(X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) - X₀.1‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
          exact dist_triangle_right _ _ _
      _ ≤ 6 * r := by linarith [hc'slab.2, hB.2]
  have htB0 : X₀.2 - (4 * r) ^ 2 < tB := by
    have e : (4 * r) ^ 2 = 16 * r ^ 2 := by ring
    rw [e]; linarith
  have hseg := chain_seg hW hNb hs h hB.1 hB.2 hc'slab.1 hc'slab.2 (Ls := 16384) (by norm_num)
    (by rw [div_le_iff₀ (by norm_num)]; push_cast; linarith)
    (by norm_num : (47 : ℝ) / 64 ≤ 63 / 64) le_rfl hk htB0
    (by
      have e : tB + ((16384 : ℕ) : ℝ) * (63 / 64 * (r / 1024) ^ 2 / Nb) +
          (r / 1024) ^ 2 * (63 / 64) / Nb = ts0 := by rw [htB, htL2]; push_cast; ring
      rw [e, hts0]; linarith)
    h0
  have htL2' : tB + ((16384 : ℕ) : ℝ) * (63 / 64 * (r / 1024) ^ 2 / Nb) = tL2 := by
    rw [htB]; push_cast; ring
  have hstart := hseg.2
  rw [htL2'] at hstart
  have hw : ρL ^ 2 * (47 / 64) / Nb ≤ ρL ^ 2 * (63 / 64) / Nb :=
    div_le_div_of_nonneg_right
      (show ρL ^ 2 * (47 / 64) ≤ ρL ^ 2 * (63 / 64) by have := sq_nonneg ρL; linarith) hNb0.le
  have hyx : ‖y - xy‖ < min κ 1 / 4 * (r / 64) / 4 := by
    have e : y - xy = d • inwardUnitNormal Ω xy := by rw [hye]; abel
    rw [e, norm_smul, hν1, Real.norm_of_nonneg hd.le, mul_one]
    exact hdY
  exact bdry_tail hκ hW hNb hγ₂ hbd hNb₁ hs h hωs hδ hxy hxyx hyΩ hyx htY0 htY1
    (by positivity)
    (fun x hx => by
      have := hstart x hx ts0 ⟨by rw [htL2]; linarith, by rw [htL2]; linarith⟩
      rwa [hts0] at this)

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
