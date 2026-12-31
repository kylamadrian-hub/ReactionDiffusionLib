/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Scale
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.SmoothBall

/-!
# Harnack chains to the hub (internal)

At scale `r` near `x₀ ∈ ∂Ω` (`P36Scale`), with `H = r/64`, `ρ_L = H/16 = r/1024` and the hub
`z* = x₀ + H ν(x₀)`:

* `chain_seg`: a segment phase between two points of the slab (`P36Scale.slab`);
* `chain_front`: from `v ≥ m` on `B(w, d_w/128)` (`d_w = dist(w, Ωᶜ)`) at time `t_s` to
  `v ≥ γ₂^{J₁ + 16384} m` on `B(z*, ρ_L/8)`, along the normal line of the foot of `w` up to
  height `H` and then along a segment of the slab; `J₁ = ⌈45 |log(H/d_w)|⌉ + 1`;
* `chain_wait`: waiting at the hub for any time `Δ ≥ 3ρ_L²/N_b`, with
  `W ≤ Δ N_b/((63/64) ρ_L²) + 1` steps.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.chain_front`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.chain_wait`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- **A segment phase in the slab.** -/
theorem chain_seg {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {A B : 𝔼}
    (hA1 : r / 64 / 2 ≤ ⟪A - X₀.1, inwardUnitNormal Ω X₀.1⟫) (hA2 : ‖A - X₀.1‖ ≤ 3 * r)
    (hB1 : r / 64 / 2 ≤ ⟪B - X₀.1, inwardUnitNormal Ω X₀.1⟫) (hB2 : ‖B - X₀.1‖ ≤ 3 * r)
    {Ls : ℕ} (hLs : 0 < Ls) (hstep : ‖B - A‖ / Ls ≤ 3 * (r / 1024) / 8)
    {σ : ℝ} (hσ1 : 47 / 64 ≤ σ) (hσ2 : σ ≤ 63 / 64) {t₁ m : ℝ} (hm : 0 ≤ m)
    (ht₁ : X₀.2 - (4 * r) ^ 2 < t₁)
    (hend : t₁ + Ls * (σ * (r / 1024) ^ 2 / Nb) + (r / 1024) ^ 2 * (63 / 64) / Nb < X₀.2)
    (h0 : ∀ x ∈ ball A (r / 1024 / 8), m ≤ v (x, t₁)) :
    (∀ x ∈ ball B (r / 1024 / 8), γ₂ ^ Ls * m ≤ v (x, t₁ + Ls * (σ * (r / 1024) ^ 2 / Nb))) ∧
      ∀ x ∈ closedBall B (r / 1024 / 2),
        ∀ s ∈ Icc (t₁ + Ls * (σ * (r / 1024) ^ 2 / Nb) + (r / 1024) ^ 2 * (47 / 64) / Nb)
          (t₁ + Ls * (σ * (r / 1024) ^ 2 / Nb) + (r / 1024) ^ 2 * (63 / 64) / Nb),
          γ₂ ^ (Ls + 1) * m ≤ v (x, s) := by
  have hr := hs.hr
  have hseg : ∀ i ≤ Ls, closedBall (segPt A B Ls i) (r / 64 / 4) ⊆ Ω ∩ ball X₀.1 (4 * r) := by
    intro i hi
    have hLs' : (0 : ℝ) < Ls := by exact_mod_cast hLs
    have ht0 : (0 : ℝ) ≤ i / Ls := by positivity
    have ht1 : (i : ℝ) / Ls ≤ 1 := by rw [div_le_one hLs']; exact_mod_cast hi
    obtain ⟨h1, h2⟩ := slab_segment ht0 ht1 hA1 hA2 hB1 hB2
    exact hs.slab h1 h2
  refine seg_phase hW hNb h (by positivity) (by linarith [hs.hr1]) hLs hstep
    (fun i hi => (closedBall_subset_closedBall (by linarith)).trans ((hseg i hi).trans
      inter_subset_left))
    (fun i hi => (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith))).trans ((hseg i hi).trans inter_subset_right))
    hσ1 hσ2 hm ht₁ hend h0

/-- **From a cell to the hub.** -/
theorem chain_front {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    (hγ₂ : 0 < γ₂)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {w : 𝔼}
    (hw : w ∈ Ω) (hwx : ‖w - X₀.1‖ ≤ 5 * r / 4) {ts m : ℝ} (hm : 0 ≤ m)
    (hts0 : X₀.2 - (4 * r) ^ 2 < ts) (hts1 : ts + r ^ 2 / 2 ≤ X₀.2)
    (h0 : ∀ x ∈ ball w (infDist w Ωᶜ / 128), m ≤ v (x, ts)) :
    ∀ x ∈ ball (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) (r / 1024 / 8),
      γ₂ ^ (⌈45 * |Real.log (r / 64 / infDist w Ωᶜ)|⌉₊ + 1) * γ₂ ^ 16384 * m ≤
        v (x, ts + 47 / 64 / Nb * nlS (infDist w Ωᶜ) (r / 64) +
          16384 * (47 / 64 * (r / 1024) ^ 2 / Nb)) := by
  have hr := hs.hr
  have hNb0 : 0 < Nb := by linarith
  obtain ⟨xw, hxw, hwe, hwb, hd⟩ := hs.foot hw
  set d := infDist w Ωᶜ with hddef
  set ν := inwardUnitNormal Ω xw with hν
  obtain ⟨hν1, -, -, -⟩ := hs.htrap xw hxw
  have hdx : d ≤ ‖w - X₀.1‖ := by
    have : X₀.1 ∈ Ωᶜ := fun h' => by
      have := hs.hx₀; rw [hs.hΩo.frontier_eq] at this; exact this.2 h'
    have := infDist_le_dist_of_mem (x := w) this
    rwa [dist_eq_norm] at this
  have hxwx : ‖xw - X₀.1‖ ≤ 5 * r / 2 := by
    have e : xw - X₀.1 = (w - X₀.1) - d • ν := by rw [hwe]; abel
    rw [e]
    calc ‖(w - X₀.1) - d • ν‖ ≤ ‖w - X₀.1‖ + ‖d • ν‖ := norm_sub_le _ _
      _ = ‖w - X₀.1‖ + d := by rw [norm_smul, hν1, Real.norm_of_nonneg hd.le, mul_one]
      _ ≤ 5 * r / 2 := by linarith
  have hwball : ball w d ⊆ ball X₀.1 (5 * r / 2) := by
    intro u hu
    rw [mem_ball, dist_eq_norm] at hu ⊢
    have := norm_sub_le_norm_sub_add_norm_sub u w X₀.1
    linarith
  have hH : (0 : ℝ) < r / 64 := by positivity
  have hmax : max d (r / 64) ≤ 5 * r / 4 := max_le (hdx.trans hwx) (by linarith)
  -- the normal-line phase
  have hnl := nl_phase hW hNb h hν1 hd hH (hmax.trans (by linarith [hs.hr1]))
    (fun t ht => by
      have ht0 : 0 < t := lt_of_lt_of_le (lt_min hd hH) ht.1
      by_cases htd : t ≤ d
      · have h1 : ball (xw + t • ν) t ⊆ ball w d := by
          rw [hwe]; exact ball_add_smul_subset hν1 htd
        exact fun u hu => ⟨hwb (h1 hu), (ball_subset_ball (by linarith)) (hwball (h1 hu))⟩
      · push Not at htd
        have htH : t ≤ r / 64 := by
          have := ht.2
          rcases le_total d (r / 64) with h' | h'
          · rw [max_eq_right h'] at this; exact this
          · rw [max_eq_left h'] at this; linarith
        exact hs.nl_ball hxw hxwx ht0 htH)
    (le_refl (47 / 64 : ℝ)) (by norm_num) hm hts0
    (by
      have h1 : max d (r / 64) ^ 2 ≤ (5 * r / 4) ^ 2 :=
        pow_le_pow_left₀ (le_max_of_le_left hd.le) hmax 2
      have h2 : 47 / 64 / Nb * (100 * max d (r / 64) ^ 2 / 256) ≤
          47 / 64 * (100 * (5 * r / 4) ^ 2 / 256) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hNb0]
        have : 47 / 64 * (100 * max d (r / 64) ^ 2 / 256) ≤
            47 / 64 * (100 * (5 * r / 4) ^ 2 / 256) := by gcongr
        nlinarith [sq_nonneg r]
      have h3 : max d (r / 64) ^ 2 / 256 * (63 / 64) / Nb ≤ (5 * r / 4) ^ 2 / 256 * (63 / 64) := by
        rw [div_le_iff₀ hNb0]
        have : max d (r / 64) ^ 2 / 256 * (63 / 64) ≤ (5 * r / 4) ^ 2 / 256 * (63 / 64) := by
          gcongr
        nlinarith [sq_nonneg r]
      nlinarith)
    (by
      intro x hx
      rw [← hwe] at hx
      exact h0 x (by rw [mem_ball] at hx ⊢; linarith))
  -- the segment phase
  have hA := hs.normal_slab hxw hxwx
  have hB := hs.hub_slab
  have hdist : ‖(X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) - (xw + (r / 64) • ν)‖ ≤ 6 * r := by
    calc _ ≤ ‖(X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) - X₀.1‖ +
          ‖(xw + (r / 64) • ν) - X₀.1‖ := by
          rw [← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm]
          exact dist_triangle_right _ _ _
      _ ≤ 6 * r := by linarith [hA.2, hB.2]
  have hnS := nlS_le hd hH
  have hseg := chain_seg hW hNb hs h hA.1 hA.2 hB.1 hB.2 (Ls := 16384) (by norm_num)
    (by
      rw [div_le_iff₀ (by norm_num)]
      push_cast
      nlinarith)
    (le_refl (47 / 64 : ℝ)) (by norm_num) (mul_nonneg (pow_nonneg hγ₂.le _) hm)
    (by
      have : 0 ≤ 47 / 64 / Nb * nlS d (r / 64) := by
        have := nlS_nonneg d (r / 64); positivity
      linarith)
    (by
      have h1 : 47 / 64 / Nb * nlS d (r / 64) ≤ 47 / 64 * (100 * (5 * r / 4) ^ 2 / 256) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hNb0]
        have h2 : max d (r / 64) ^ 2 ≤ (5 * r / 4) ^ 2 :=
          pow_le_pow_left₀ (le_max_of_le_left hd.le) hmax 2
        nlinarith [sq_nonneg r, nlS_nonneg d (r / 64)]
      have h3 : (16384 : ℕ) * (47 / 64 * (r / 1024) ^ 2 / Nb) ≤
          16384 * (47 / 64 * (r / 1024) ^ 2) := by
        push_cast
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        rw [div_le_iff₀ hNb0]; nlinarith [sq_nonneg r]
      have h4 : (r / 1024) ^ 2 * (63 / 64) / Nb ≤ (r / 1024) ^ 2 * (63 / 64) := by
        rw [div_le_iff₀ hNb0]; nlinarith [sq_nonneg r]
      nlinarith)
    (fun x hx => hnl x (by convert hx using 2; ring))
  intro x hx
  have := hseg.1 x hx
  push_cast at this
  calc _ = γ₂ ^ 16384 * (γ₂ ^ (⌈45 * |Real.log (r / 64 / d)|⌉₊ + 1) * m) := by ring
    _ ≤ _ := this

/-- **Waiting at the hub.** -/
theorem chain_wait {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r r₀ K L : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (hs : P36Scale Ω r₀ K L r X₀.1) (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v)
    {t₃ tB k : ℝ} (hk : 0 ≤ k) (ht₃ : X₀.2 - (4 * r) ^ 2 < t₃)
    (hΔ : t₃ + 3 * (r / 1024) ^ 2 / Nb ≤ tB) (hend : tB + (r / 1024) ^ 2 * (63 / 64) / Nb < X₀.2)
    (h0 : ∀ x ∈ ball (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) (r / 1024 / 8), k ≤ v (x, t₃)) :
    ∃ W : ℕ, (W : ℝ) ≤ (tB - t₃) * Nb / (63 / 64 * (r / 1024) ^ 2) + 1 ∧
      ∀ x ∈ ball (X₀.1 + (r / 64) • inwardUnitNormal Ω X₀.1) (r / 1024 / 8),
        γ₂ ^ W * k ≤ v (x, tB) := by
  have hr := hs.hr
  have hNb0 : 0 < Nb := by linarith
  set u : ℝ := (r / 1024) ^ 2 with hu
  have hu0 : 0 < u := by positivity
  set Δ := tB - t₃ with hΔdef
  have hΔ0 : 3 * u / Nb ≤ Δ := by linarith
  set W : ℕ := ⌈Δ * Nb / (63 / 64 * u)⌉₊ with hWdef
  have hX : 0 < Δ * Nb / (63 / 64 * u) := by
    have : 0 < Δ := lt_of_lt_of_le (by positivity) hΔ0
    positivity
  have hW1 : 0 < W := Nat.ceil_pos.2 hX
  have hW1' : (0 : ℝ) < W := by exact_mod_cast hW1
  have hWle : (W : ℝ) ≤ Δ * Nb / (63 / 64 * u) + 1 := (Nat.ceil_lt_add_one hX.le).le
  have hWge : Δ * Nb / (63 / 64 * u) ≤ W := Nat.le_ceil _
  set σ : ℝ := Δ * Nb / (W * u) with hσ
  have hσ2 : σ ≤ 63 / 64 := by
    rw [hσ, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ (by positivity)] at hWge
    linarith
  have hσ1 : 47 / 64 ≤ σ := by
    rw [hσ, le_div_iff₀ (by positivity)]
    have h1 : 3 ≤ Δ * Nb / u := by
      rw [le_div_iff₀ hu0]; rw [div_le_iff₀ hNb0] at hΔ0; linarith
    have h2 : (W : ℝ) ≤ Δ * Nb / u * (64 / 63) + 1 := by
      have e : Δ * Nb / (63 / 64 * u) = Δ * Nb / u * (64 / 63) := by field_simp
      linarith
    have h3 : 47 / 64 * (W : ℝ) ≤ Δ * Nb / u := by nlinarith
    have h4 : Δ * Nb / u * u = Δ * Nb := by field_simp
    nlinarith
  have htime : t₃ + W * (σ * u / Nb) = tB := by
    rw [hσ]; field_simp; rw [hΔdef]; ring
  have hseg := chain_seg hW hNb hs h hs.hub_slab.1 hs.hub_slab.2 hs.hub_slab.1 hs.hub_slab.2
    hW1 (by rw [sub_self, norm_zero, zero_div]; positivity) hσ1 hσ2 hk ht₃
    (by rw [← hu, htime]; exact hend) h0
  refine ⟨W, hWle, fun x hx => ?_⟩
  have := hseg.1 x hx
  rwa [← hu, htime] at this

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
