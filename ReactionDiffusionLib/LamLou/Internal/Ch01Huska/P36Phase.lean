/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Walk
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.P36Geom

/-!
# The phases of the Harnack chains (internal)

Two instances of `p36_walk` (through `P36WalkProp`):

* `nl_phase`: along the normal line `x' + h ν` from height `hs` to height `he`, with radii
  `h/16` and heights `nlh hs he J j`, `J = ⌈45 |log(he/hs)|⌉ + 1`; the total delay is at most
  `(σ/N_b) · 100 max(hs, he)²/256`.
* `seg_phase`: along a segment `A → B` with constant radius `ρ_L` and `L` steps of length
  `≤ 3ρ_L/8` (with `A = B` a waiting phase).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.nl_phase`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.seg_phase`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Nesting of consecutive balls along a normal line. -/
theorem nl_nest {x' ν : 𝔼} (hν : ‖ν‖ = 1) {h h' : ℝ} (hh : 0 < h) (h1 : 44 / 45 * h ≤ h')
    (h2 : h' ≤ 45 / 44 * h) :
    ball (x' + h' • ν) (h' / 16 / 8) ⊆ closedBall (x' + h • ν) (h / 16 / 2) := by
  intro u hu
  rw [mem_ball, dist_eq_norm] at hu
  rw [mem_closedBall, dist_eq_norm]
  have e : u - (x' + h • ν) = (u - (x' + h' • ν)) + (h' - h) • ν := by
    rw [sub_smul]; abel
  rw [e]
  have h3 : ‖(h' - h) • ν‖ ≤ h / 44 := by
    rw [norm_smul, hν, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  calc ‖(u - (x' + h' • ν)) + (h' - h) • ν‖ ≤ ‖u - (x' + h' • ν)‖ + ‖(h' - h) • ν‖ :=
        norm_add_le _ _
    _ ≤ h / 16 / 2 := by linarith

theorem nlh_ge_min {hs he : ℝ} (hs0 : 0 < hs) (he0 : 0 < he) {J j : ℕ} (hJ : 0 < J)
    (hjJ : j ≤ J) : min hs he ≤ nlh hs he J j := by
  unfold nlh
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have ht0 : (0 : ℝ) ≤ j / J := by positivity
  have ht1 : (j : ℝ) / J ≤ 1 := by rw [div_le_one hJ']; exact_mod_cast hjJ
  rcases le_total (Real.log (he / hs)) 0 with hl | hl
  · have : he / hs ≤ Real.exp ((j : ℝ) / J * Real.log (he / hs)) := by
      rw [← Real.exp_log (show 0 < he / hs by positivity), Real.exp_le_exp, Real.exp_log
        (show 0 < he / hs by positivity)]
      nlinarith
    calc min hs he ≤ he := min_le_right _ _
      _ = hs * (he / hs) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hs0.le
  · have : 1 ≤ Real.exp ((j : ℝ) / J * Real.log (he / hs)) := by
      rw [Real.one_le_exp_iff]; exact mul_nonneg ht0 hl
    calc min hs he ≤ hs * 1 := by rw [mul_one]; exact min_le_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left this hs0.le

/-- The total squared radius of a normal-line chain, `∑_{j<J} (h_j/16)²`. -/
@[expose] def nlS (hs he : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (⌈45 * |Real.log (he / hs)|⌉₊ + 1),
    (nlh hs he (⌈45 * |Real.log (he / hs)|⌉₊ + 1) j / 16) ^ 2

theorem nlS_nonneg (hs he : ℝ) : 0 ≤ nlS hs he :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem nlS_le {hs he : ℝ} (hs0 : 0 < hs) (he0 : 0 < he) :
    nlS hs he ≤ 100 * max hs he ^ 2 / 256 := by
  have := nlh_sum_sq_le hs0 he0
  unfold nlS
  calc _ = (∑ i ∈ Finset.range (⌈45 * |Real.log (he / hs)|⌉₊ + 1),
        nlh hs he (⌈45 * |Real.log (he / hs)|⌉₊ + 1) i ^ 2) / 256 := by
        rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
    _ ≤ 100 * max hs he ^ 2 / 256 := by gcongr

theorem nlS_ge (hs he : ℝ) : (hs / 16) ^ 2 ≤ nlS hs he := by
  unfold nlS
  have h := Finset.single_le_sum (f := fun j => (nlh hs he (⌈45 * |Real.log (he / hs)|⌉₊ + 1) j /
    16) ^ 2) (s := Finset.range (⌈45 * |Real.log (he / hs)|⌉₊ + 1)) (fun j _ => sq_nonneg _)
    (Finset.mem_range.2 (Nat.succ_pos _))
  simpa [nlh_zero] using h

/-- **The normal-line phase.** -/
theorem nl_phase {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {x' ν : 𝔼} (hν : ‖ν‖ = 1) {hs he : ℝ}
    (hs0 : 0 < hs) (he0 : 0 < he) (hmax : max hs he ≤ 16)
    (hball : ∀ t ∈ Icc (min hs he) (max hs he), ball (x' + t • ν) t ⊆ Ω ∩ ball X₀.1 (4 * r))
    {σ : ℝ} (hσ1 : 47 / 64 ≤ σ) (hσ2 : σ ≤ 63 / 64) {t₁ m : ℝ} (hm : 0 ≤ m)
    (ht₁ : X₀.2 - (4 * r) ^ 2 < t₁)
    (hend : t₁ + σ / Nb * (100 * max hs he ^ 2 / 256) + max hs he ^ 2 / 256 * (63 / 64) / Nb <
      X₀.2)
    (h0 : ∀ x ∈ ball (x' + hs • ν) (hs / 16 / 8), m ≤ v (x, t₁)) :
    ∀ x ∈ ball (x' + he • ν) (he / 16 / 8),
      γ₂ ^ (⌈45 * |Real.log (he / hs)|⌉₊ + 1) * m ≤ v (x, t₁ + σ / Nb * nlS hs he) := by
  set J := ⌈45 * |Real.log (he / hs)|⌉₊ + 1 with hJ
  have hJpos : 0 < J := by omega
  have hJge : |Real.log (he / hs)| ≤ J / 45 := by
    rw [hJ]; push_cast
    have := Nat.le_ceil (45 * |Real.log (he / hs)|)
    linarith
  have hNb0 : 0 < Nb := by linarith
  set hh : ℕ → ℝ := nlh hs he J with hhh
  set ts : ℕ → ℝ := fun j => t₁ + σ / Nb * ∑ i ∈ Finset.range j, (hh i / 16) ^ 2 with hts
  have hsum : ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 ≤ 100 * max hs he ^ 2 / 256 := by
    have := nlh_sum_sq_le hs0 he0
    rw [← hJ] at this
    calc ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 = (∑ i ∈ Finset.range J, hh i ^ 2) / 256 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 100 * max hs he ^ 2 / 256 := by gcongr
  have hσNb : 0 ≤ σ / Nb := by positivity
  have htsle : ∀ j ≤ J, ts j ≤ t₁ + σ / Nb * (100 * max hs he ^ 2 / 256) := by
    intro j hj
    simp only [hts]
    have : ∑ i ∈ Finset.range j, (hh i / 16) ^ 2 ≤ ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
        fun i _ _ => sq_nonneg _
    nlinarith
  have htsge : ∀ j, t₁ ≤ ts j := by
    intro j; simp only [hts]
    have : 0 ≤ ∑ i ∈ Finset.range j, (hh i / 16) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hmem : ∀ j ≤ J, hh j ∈ Icc (min hs he) (max hs he) := fun j hj =>
    ⟨nlh_ge_min hs0 he0 hJpos hj, nlh_le_max hs0 he0 hj⟩
  have hpos : ∀ j, 0 < hh j := fun j => nlh_pos hs0 _ _
  have hW' := hW Ω κ ω r X₀ a b p c p0 v h (fun j => x' + hh j • ν) (fun j => hh j / 16) ts J m
    hm
    (fun j hj => ⟨by have := hpos j; positivity, by
      have := (hmem j hj).2; linarith⟩)
    (fun j hj => (closedBall_subset_ball (by have := hpos j; linarith)).trans
      ((hball _ (hmem j hj)).trans inter_subset_left))
    (fun j hj => (ball_subset_ball (by have := hpos j; linarith)).trans
      ((hball _ (hmem j hj)).trans inter_subset_right))
    (fun j hj => by
      have hq := nlh_ratio_le hJpos hJge
      have hs1 : hh (j + 1) = hh j * Real.exp (Real.log (he / hs) / J) :=
        nlh_succ hs he hJpos j
      have hp := hpos j
      refine nl_nest hν hp ?_ ?_
      · rw [hs1]; nlinarith [hq.2]
      · rw [hs1]; nlinarith [hq.1])
    (fun j hj => by
      simp only [hts, Finset.sum_range_succ]
      constructor
      · have : σ / Nb * (hh j / 16) ^ 2 ≥ (hh j / 16) ^ 2 * (47 / 64) / Nb := by
          rw [ge_iff_le, div_le_iff₀ hNb0]
          have : σ / Nb * Nb = σ := by field_simp
          nlinarith [sq_nonneg (hh j / 16)]
        nlinarith
      · have : σ / Nb * (hh j / 16) ^ 2 ≤ (hh j / 16) ^ 2 * (63 / 64) / Nb := by
          rw [le_div_iff₀ hNb0]
          have : σ / Nb * Nb = σ := by field_simp
          nlinarith [sq_nonneg (hh j / 16)]
        nlinarith)
    (by simpa [hts] using ht₁)
    (fun j hj => by
      have h1 := htsle j hj
      have h2 : (hh j / 16) ^ 2 ≤ max hs he ^ 2 / 256 := by
        have := (hmem j hj).2
        have := hpos j
        rw [div_pow]
        have : hh j ^ 2 ≤ max hs he ^ 2 := pow_le_pow_left₀ (hpos j).le (hmem j hj).2 2
        linarith
      have h3 : (hh j / 16) ^ 2 * (63 / 64) / Nb ≤ max hs he ^ 2 / 256 * (63 / 64) / Nb := by
        gcongr
      linarith)
    (by
      intro x hx
      have e : hh 0 = hs := nlh_zero hs he J
      have hts0 : ts 0 = t₁ := by simp [hts]
      rw [hts0]
      exact h0 x (by simpa [e] using hx))
  intro x hx
  have e : hh J = he := nlh_self hs0 he0 hJpos
  have := hW'.1 J le_rfl x (by simpa [e] using hx)
  exact this

/-- **The normal-line phase, scheduled backward** (`σ = 63/64`: each time window ends at the
start of the next step, so only the last window end must precede `t₀`). -/
theorem nl_phase_back {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {x' ν : 𝔼} (hν : ‖ν‖ = 1) {hs he : ℝ}
    (hs0 : 0 < hs) (he0 : 0 < he) (hmax : max hs he ≤ 16)
    (hball : ∀ t ∈ Icc (min hs he) (max hs he), ball (x' + t • ν) t ⊆ Ω ∩ ball X₀.1 (4 * r))
    {t₁ m : ℝ} (hm : 0 ≤ m)
    (ht₁ : X₀.2 - (4 * r) ^ 2 < t₁)
    (hend : t₁ + 63 / 64 / Nb * nlS hs he + (he / 16) ^ 2 * (63 / 64) / Nb < X₀.2)
    (h0 : ∀ x ∈ ball (x' + hs • ν) (hs / 16 / 8), m ≤ v (x, t₁)) :
    ∀ x ∈ ball (x' + he • ν) (he / 16 / 8),
      γ₂ ^ (⌈45 * |Real.log (he / hs)|⌉₊ + 1) * m ≤ v (x, t₁ + 63 / 64 / Nb * nlS hs he) := by
  set J := ⌈45 * |Real.log (he / hs)|⌉₊ + 1 with hJ
  have hJpos : 0 < J := by omega
  have hJge : |Real.log (he / hs)| ≤ J / 45 := by
    rw [hJ]; push_cast
    have := Nat.le_ceil (45 * |Real.log (he / hs)|)
    linarith
  have hNb0 : 0 < Nb := by linarith
  set σ : ℝ := 63 / 64 with hσ
  have hσ1 : 47 / 64 ≤ σ := by norm_num
  have hσ2 : σ ≤ 63 / 64 := le_rfl
  set hh : ℕ → ℝ := nlh hs he J with hhh
  set ts : ℕ → ℝ := fun j => t₁ + σ / Nb * ∑ i ∈ Finset.range j, (hh i / 16) ^ 2 with hts
  have hsum : ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 ≤ 100 * max hs he ^ 2 / 256 := by
    have := nlh_sum_sq_le hs0 he0
    rw [← hJ] at this
    calc ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 = (∑ i ∈ Finset.range J, hh i ^ 2) / 256 := by
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 100 * max hs he ^ 2 / 256 := by gcongr
  have hσNb : 0 ≤ σ / Nb := by positivity
  have htsle : ∀ j ≤ J, ts j ≤ t₁ + σ / Nb * (100 * max hs he ^ 2 / 256) := by
    intro j hj
    simp only [hts]
    have : ∑ i ∈ Finset.range j, (hh i / 16) ^ 2 ≤ ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hj)
        fun i _ _ => sq_nonneg _
    nlinarith
  have htsge : ∀ j, t₁ ≤ ts j := by
    intro j; simp only [hts]
    have : 0 ≤ ∑ i ∈ Finset.range j, (hh i / 16) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  have hmem : ∀ j ≤ J, hh j ∈ Icc (min hs he) (max hs he) := fun j hj =>
    ⟨nlh_ge_min hs0 he0 hJpos hj, nlh_le_max hs0 he0 hj⟩
  have hpos : ∀ j, 0 < hh j := fun j => nlh_pos hs0 _ _
  have hW' := hW Ω κ ω r X₀ a b p c p0 v h (fun j => x' + hh j • ν) (fun j => hh j / 16) ts J m
    hm
    (fun j hj => ⟨by have := hpos j; positivity, by
      have := (hmem j hj).2; linarith⟩)
    (fun j hj => (closedBall_subset_ball (by have := hpos j; linarith)).trans
      ((hball _ (hmem j hj)).trans inter_subset_left))
    (fun j hj => (ball_subset_ball (by have := hpos j; linarith)).trans
      ((hball _ (hmem j hj)).trans inter_subset_right))
    (fun j hj => by
      have hq := nlh_ratio_le hJpos hJge
      have hs1 : hh (j + 1) = hh j * Real.exp (Real.log (he / hs) / J) :=
        nlh_succ hs he hJpos j
      have hp := hpos j
      refine nl_nest hν hp ?_ ?_
      · rw [hs1]; nlinarith [hq.2]
      · rw [hs1]; nlinarith [hq.1])
    (fun j hj => by
      simp only [hts, Finset.sum_range_succ]
      constructor
      · have : σ / Nb * (hh j / 16) ^ 2 ≥ (hh j / 16) ^ 2 * (47 / 64) / Nb := by
          rw [ge_iff_le, div_le_iff₀ hNb0]
          have : σ / Nb * Nb = σ := by field_simp
          nlinarith [sq_nonneg (hh j / 16)]
        nlinarith
      · have : σ / Nb * (hh j / 16) ^ 2 ≤ (hh j / 16) ^ 2 * (63 / 64) / Nb := by
          rw [le_div_iff₀ hNb0]
          have : σ / Nb * Nb = σ := by field_simp
          nlinarith [sq_nonneg (hh j / 16)]
        nlinarith)
    (by simpa [hts] using ht₁)
    (fun j hj => by
      rcases Nat.lt_or_ge j J with hjJ | hjJ
      · -- the window of step `j` ends at `t_{j+1} ≤ t_J`
        have h1 : ts j + (hh j / 16) ^ 2 * (63 / 64) / Nb = ts (j + 1) := by
          simp only [hts, Finset.sum_range_succ, hσ]; ring
        have h2 : ts (j + 1) ≤ ts J := by
          simp only [hts]
          have : ∑ i ∈ Finset.range (j + 1), (hh i / 16) ^ 2 ≤
              ∑ i ∈ Finset.range J, (hh i / 16) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.2 hjJ)
              fun i _ _ => sq_nonneg _
          nlinarith
        have h3 : ts J + (he / 16) ^ 2 * (63 / 64) / Nb < X₀.2 := by
          simp only [hts]; unfold nlS at hend; rw [← hJ] at hend; linarith
        have h4 : 0 ≤ (he / 16) ^ 2 * (63 / 64) / Nb := by positivity
        linarith
      · have hjJ' : j = J := le_antisymm hj hjJ
        rw [hjJ']
        have e : hh J = he := nlh_self hs0 he0 hJpos
        rw [e]
        have h3 : ts J = t₁ + σ / Nb * nlS hs he := by simp only [hts]; unfold nlS; rw [← hJ]
        rw [h3]; linarith)
    (by
      intro x hx
      have e : hh 0 = hs := nlh_zero hs he J
      have hts0 : ts 0 = t₁ := by simp [hts]
      rw [hts0]
      exact h0 x (by simpa [e] using hx))
  intro x hx
  have e : hh J = he := nlh_self hs0 he0 hJpos
  have := hW'.1 J le_rfl x (by simpa [e] using hx)
  exact this

/-- **The segment phase.** -/
theorem seg_phase {lam Λ Nb γ₂ : ℝ} (hW : @P36WalkProp n lam Λ Nb γ₂) (hNb : 1 ≤ Nb)
    {Ω : Set 𝔼} {κ : ℝ} {ω : ℝ → ℝ} {r : ℝ} {X₀ : 𝔼 × ℝ}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b p : 𝔼 × ℝ → 𝔼} {c p0 v : 𝔼 × ℝ → ℝ}
    (h : P36Hyp Ω κ lam Λ ω r X₀ a b p c p0 v) {A B : 𝔼} {ρL : ℝ} (hρL : 0 < ρL)
    (hρL1 : ρL ≤ 1) {L : ℕ} (hL : 0 < L) (hstep : ‖B - A‖ / L ≤ 3 * ρL / 8)
    (hcl : ∀ i ≤ L, closedBall (segPt A B L i) ρL ⊆ Ω)
    (hB4 : ∀ i ≤ L, ball (segPt A B L i) (2 * ρL) ⊆ ball X₀.1 (4 * r))
    {σ : ℝ} (hσ1 : 47 / 64 ≤ σ) (hσ2 : σ ≤ 63 / 64) {t₁ m : ℝ} (hm : 0 ≤ m)
    (ht₁ : X₀.2 - (4 * r) ^ 2 < t₁)
    (hend : t₁ + L * (σ * ρL ^ 2 / Nb) + ρL ^ 2 * (63 / 64) / Nb < X₀.2)
    (h0 : ∀ x ∈ ball A (ρL / 8), m ≤ v (x, t₁)) :
    (∀ x ∈ ball B (ρL / 8), γ₂ ^ L * m ≤ v (x, t₁ + L * (σ * ρL ^ 2 / Nb))) ∧
      ∀ x ∈ closedBall B (ρL / 2),
        ∀ s ∈ Icc (t₁ + L * (σ * ρL ^ 2 / Nb) + ρL ^ 2 * (47 / 64) / Nb)
          (t₁ + L * (σ * ρL ^ 2 / Nb) + ρL ^ 2 * (63 / 64) / Nb),
          γ₂ ^ (L + 1) * m ≤ v (x, s) := by
  have hNb0 : 0 < Nb := by linarith
  have hδ : 0 ≤ σ * ρL ^ 2 / Nb := by positivity
  have hW' := hW Ω κ ω r X₀ a b p c p0 v h (segPt A B L) (fun _ => ρL)
    (fun i => t₁ + i * (σ * ρL ^ 2 / Nb)) L m hm (fun _ _ => ⟨hρL, hρL1⟩) hcl hB4
    (fun i _ => by
      intro u hu
      rw [mem_ball, dist_eq_norm] at hu
      rw [mem_closedBall, dist_eq_norm]
      have h1 := dist_segPt_succ A B hL i
      calc ‖u - segPt A B L i‖ = ‖(u - segPt A B L (i + 1)) +
            (segPt A B L (i + 1) - segPt A B L i)‖ := by congr 1; abel
        _ ≤ ‖u - segPt A B L (i + 1)‖ + ‖segPt A B L (i + 1) - segPt A B L i‖ :=
            norm_add_le _ _
        _ ≤ ρL / 2 := by rw [h1]; linarith)
    (fun i _ => by
      push_cast
      constructor
      · have : ρL ^ 2 * (47 / 64) / Nb ≤ σ * ρL ^ 2 / Nb := by
          apply div_le_div_of_nonneg_right _ hNb0.le; nlinarith [sq_nonneg ρL]
        nlinarith
      · have : σ * ρL ^ 2 / Nb ≤ ρL ^ 2 * (63 / 64) / Nb := by
          apply div_le_div_of_nonneg_right _ hNb0.le; nlinarith [sq_nonneg ρL]
        nlinarith)
    (by simpa using ht₁)
    (fun i hi => by
      have : (i : ℝ) * (σ * ρL ^ 2 / Nb) ≤ L * (σ * ρL ^ 2 / Nb) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hδ
      linarith)
    (by simpa [segPt_zero] using h0)
  refine ⟨fun x hx => ?_, fun x hx s hs => ?_⟩
  · have := hW'.1 L le_rfl x (by simpa [segPt_self A B hL] using hx)
    simpa using this
  · exact hW'.2 x (by simpa [segPt_self A B hL] using hx) s (by simpa using hs)

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
