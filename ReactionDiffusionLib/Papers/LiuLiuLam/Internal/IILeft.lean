/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
public import ReactionDiffusionLib.Papers.LiuLiuLam.II.SimExpAtBot
public import Mathlib.Analysis.SpecialFunctions.Exp
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.ILeft
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPair
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IPairCompare
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.KPPAhead
import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVReflect
import ReactionDiffusionLib.LVTravelingWaves.FasterWaveExistence
import ReactionDiffusionLib.LVTravelingWaves.StrictMonoOfMonotoneWave
import ReactionDiffusionLib.Competition.ExistsMinimalLVWaveSpeed
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The left zone for exponentially decaying data: tools

Tools for Q. Liu, S. Liu, K.-Y. Lam II (the zone `x < c₋t` of Theorems 1.3 and 1.5). For a
classical solution of `u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` with data in
`[0, 1]`:

* `v_le_exp_left_of_simExp`: if `v₀ ∼ e^{ℓx}` at `−∞`, then for every `μ ∈ (0, ℓ]`,
  `v(t, x) ≤ Ce^{μ(x + (dμ + r/μ)t)}` (KPP barrier for the reflected `v`);
* `v_small_far_left_of_simExp`: `v → 0` uniformly on `x ≤ γt` for some `γ ≤ 0`;
* `exists_slowWave`: for `M < c₀` and a nonnegative wave `(u⋆, v⋆) → (0, 1)` of speed `< c₀`,
  a strictly monotone wave of a speed `c ∈ (M, c₀)` whose `U`-component is bounded below by
  `κe^{−λξ}` far ahead, `λ` the smaller root of `λ² − cλ + 1 − a = 0`;
* `slowPair_decay`: the analogue of `enlargedPair_decay` in which the data decay only at the
  rate `λ` of the wave.
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.LV GirardinLam.Internal LiuLiuLam.Internal.PartI

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Exponential decay of `v` to the left.** If `v₀ ∼ e^{ℓx}` at `−∞`, then for every
`μ ∈ (0, ℓ]` there is `C ≥ 0` with `v(t, x) ≤ Ce^{μ(x + (dμ + r/μ)t)}` for `t ≥ 0`. -/
theorem v_le_exp_left_of_simExp (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {ℓ : ℝ}
    (hbot : LiuLiuLam.II.simExpAtBot v₀ ℓ) {μ : ℝ} (hμ : 0 < μ) (hμℓ : μ ≤ ℓ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t → ∀ x,
      v t x ≤ C * exp (μ * (x + (d * μ + r / μ) * t)) := by
  have hsol' := lvClassical_reflect hsol
  have htop : LiuLiuLam.II.simExpAtTop (fun x => v₀ (-x)) ℓ := by
    obtain ⟨m, M, hm, hev⟩ := hbot
    refine ⟨m, M, hm, (tendsto_neg_atTop_atBot.eventually hev).mono fun x hx => ?_⟩
    simp only [mul_neg, neg_neg] at hx
    exact hx
  obtain ⟨C, hC, hCi⟩ := LiuLiuLam.Internal.ThmB.init_le_of_simExp hμ hμℓ
    (fun x => (hv₀I (-x)).2) htop
  have hmem := lvClassical_mem_Icc hd hr ha hb (fun x => hu₀I (-x)) (fun x => hv₀I (-x)) hsol'
  obtain ⟨-, hV, -, hVeq⟩ := lvClassical_hasC21 hsol'
  refine ⟨C, hC, fun t ht x => ?_⟩
  have key := LiuLiuLam.Internal.ThmB.exp_ahead (w := fun t x => v t (-x)) (D := d) (ρ := r)
    (μ := μ) hd hr hμ hC hV hsol'.2.1
    (fun t ht x => ⟨(hmem t ht x).2.1, (hmem t ht x).2.2⟩)
    (fun p hp => by
      have e := hVeq p hp
      have h0 := hmem p.1 (le_of_lt hp.1) p.2
      have h1 : 0 ≤ r * v p.1 (-p.2) * (b * u p.1 (-p.2)) := by
        have := h0.1.1; have := h0.2.1; positivity
      linarith)
    (fun y => by
      rw [(hsol.2.2.2.2.2.1 (-y)).2]
      exact hCi y)
    t ht (-x)
  simp only [neg_neg] at key
  refine key.trans_eq ?_
  congr 2
  ring

/-- `v → 0` uniformly on `x ≤ γt` for some `γ ≤ 0` (`v₀ ∼ e^{ℓx}` at `−∞`, `ℓ > 0`). -/
theorem v_small_far_left_of_simExp (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hbot : LiuLiuLam.II.simExpAtBot v₀ ℓ) :
    ∃ γ : ℝ, γ ≤ 0 ∧ ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, x ≤ γ * t → v t x ≤ δ := by
  obtain ⟨C, hC, hR⟩ := v_le_exp_left_of_simExp hd hr ha hb hu₀I hv₀I hsol hbot hℓ le_rfl
  set S := d * ℓ + r / ℓ with hS
  have hS0 : 0 < S := by positivity
  refine ⟨-(S + 1), by linarith, fun δ hδ => ?_⟩
  set K := max C 1 with hK
  have hK0 : 0 < K := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨max 0 ((log K - log δ) / ℓ), fun t ht x hx => ?_⟩
  have ht0 : 0 ≤ t := (le_max_left _ _).trans ht
  have ht1 : (log K - log δ) / ℓ ≤ t := (le_max_right _ _).trans ht
  rw [div_le_iff₀ hℓ] at ht1
  refine (hR t ht0 x).trans ?_
  calc C * exp (ℓ * (x + S * t)) ≤ K * exp (-(ℓ * t)) := by
        refine mul_le_mul (le_max_left _ _) (exp_le_exp.2 ?_) (exp_pos _).le hK0.le
        have : x + S * t ≤ -t := by linarith
        nlinarith
    _ = exp (log K + -(ℓ * t)) := by rw [exp_add, exp_log hK0]
    _ ≤ exp (log δ) := exp_le_exp.2 (by linarith)
    _ = δ := exp_log hδ

/-- **A slow-tail wave between two speeds.** If `M < c₀` and some nonnegative wave
`(u⋆, v⋆) → (0, 1)` has speed `c₁ < c₀`, there are `c ∈ (M, c₀)`, `c > 0`, and a strictly
monotone wave `(U, V)` of speed `c` with `U ξ ≥ κe^{−λξ}` for large `ξ`, where `λ > 0` is the
smaller root of `λ² − cλ + 1 − a = 0` (`2λ < c`). -/
theorem exists_slowWave {c₀ M : ℝ} (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1) (hM : M < c₀)
    (hw : ∃ c₁ U₁ V₁, IsLVTravelingWave d r a b c₁ U₁ V₁ ∧ (∀ ξ, 0 ≤ U₁ ξ ∧ 0 ≤ V₁ ξ) ∧
      c₁ < c₀) :
    ∃ c lam : ℝ, M < c ∧ c < c₀ ∧ 0 < c ∧ 0 < lam ∧ lam ^ 2 - c * lam + (1 - a) = 0 ∧
      2 * lam < c ∧ ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c U V ∧
        (∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) ∧ Antitone U ∧
        ∃ κ ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ → κ * exp (-(lam * ξ)) ≤ U ξ := by
  obtain ⟨c₁, U₁, V₁, hW₁, hn₁, hc₁c₀⟩ := hw
  obtain ⟨cS, hcS1, -, hex, hmin⟩ := exists_minimal_lvWave_speed hd hr ha₀ ha₁ hb₀
  have hcSc₁ := hmin c₁ U₁ V₁ hW₁ hn₁
  obtain ⟨U₀, V₀, hW₀, -, hmono₀⟩ := hex cS le_rfl
  have hsa0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  have hsa2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  set Mx := max cS M with hMx
  have hMc₀ : Mx < c₀ := max_lt (by linarith) hM
  set c := (Mx + c₀) / 2 with hc
  have hcS : cS < c := by rw [hc]; linarith [le_max_left cS M]
  have hcM : M < c := by rw [hc]; linarith [le_max_right cS M]
  have hcc₀ : c < c₀ := by rw [hc]; linarith
  have hc0 : 0 < c := by linarith
  have hdisc : 0 < c ^ 2 - 4 * (1 - a) := by
    have h1 : 2 * Real.sqrt (1 - a) < c := by linarith
    have h2 := pow_lt_pow_left₀ h1 (by positivity) (two_ne_zero)
    have e : (2 * Real.sqrt (1 - a)) ^ 2 = 4 * (1 - a) := by rw [mul_pow, hsa2]; ring
    linarith
  set q := Real.sqrt (c ^ 2 - 4 * (1 - a)) with hq
  have hq0 : 0 < q := Real.sqrt_pos.2 hdisc
  have hq2 : q ^ 2 = c ^ 2 - 4 * (1 - a) := Real.sq_sqrt hdisc.le
  have hqc : q < c := by
    have h1 : q ^ 2 < c ^ 2 := by linarith
    exact lt_of_pow_lt_pow_left₀ 2 hc0.le h1
  set lam := (c - q) / 2 with hlam
  set Lam := (c + q) / 2 with hLam
  have hlam0 : 0 < lam := by rw [hlam]; linarith
  have hsum : lam + Lam = c := by rw [hlam, hLam]; ring
  have hprod : lam * Lam = 1 - a := by rw [hlam, hLam]; linear_combination (-1 / 4 : ℝ) * hq2
  have hlL : lam < Lam := by rw [hlam, hLam]; linarith
  have hchar : lam ^ 2 - c * lam + (1 - a) = 0 := by
    rw [← hprod, ← hsum]; ring
  obtain ⟨β₀, hbβ, -, hall⟩ :=
    exists_fasterWave_of_lt_one hd hr ha₀ ha₁ hb₀ hb₁ hcS hsum hprod hlam0 hlL hW₀ hmono₀
  obtain ⟨U, V, hW, hUa, hVm, -, κ, C, ξs, hκ, htail⟩ := hall b le_rfl hbβ.le
  have hmono := lvWave_deriv_strict_of_monotone hd hr ha₀.le ha₁ hb₀ hW hUa hVm
  exact ⟨c, lam, hcM, hcc₀, hc0, hlam0, hchar, by linarith, U, V, hW, hmono, hUa,
    κ, ξs, hκ, fun ξ hξ => (htail ξ hξ).1⟩

/-- **Data of the enlarged pair of a slow-tail wave.** As `enlargedPair_prep`, with the lower
bound `U(z + ξ₁) ≥ κe^{−λz}` (`z ≥ 0`) at the tail rate `λ` of the wave. -/
theorem slowPair_prep (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b) (hb1 : b < 1)
    {c c' lam : ℝ} {U V : ℝ → ℝ} (hw : IsLVTravelingWave d r a b c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) (hc : 0 < c) (hcc : c < c') (hlam : 0 < lam)
    (htail : ∃ κ ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ → κ * exp (-(lam * ξ)) ≤ U ξ) :
    ∃ p q₀ θ m ξ₁ κ : ℝ, 0 < p ∧ 0 < q₀ ∧ 0 < θ ∧ 0 < m ∧ 0 < κ ∧
      (∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) ∧ (∀ ξ, p < V ξ ∧ V ξ ≤ 1) ∧
      (∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + c' * deriv U ξ +
          (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + c' * ((1 + θ) * deriv U ξ) +
          (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0) ∧
      (∀ ξ, 0 ≤ d * deriv (deriv V) ξ + c' * deriv V ξ +
          r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ))) ∧
      (∀ ξ, ξ ≤ ξ₁ → lvUStar a b + m / 2 ≤ min (U ξ + q₀) ((1 + θ) * U ξ) ∧
        V ξ - p ≤ lvVStar a b - m / 2) ∧
      ∀ z, 0 ≤ z → κ * exp (-(lam * z)) ≤ U (z + ξ₁) := by
  obtain ⟨p, q₀, θ, hp, -, hq₀, -, hθ, -, -, hUb, hVb, hA₁, hA₂, hB⟩ :=
    exists_enlargedPair hr ha0 ha1 hb0 hb1 hw hmono hc hcc one_pos
  obtain ⟨κ₀, ξs, hκ₀, htl⟩ := htail
  have hUm := hw.2.2.2.2.1
  have hVm := hw.2.2.2.2.2.1
  have hUanti : Antitone U :=
    antitone_of_deriv_nonpos (hw.1.differentiable (by norm_num)) fun ξ => (hmono ξ).1.le
  have hkU : U 0 ≤ lvUStar a b :=
    ge_of_tendsto hUm (eventually_atBot.2 ⟨0, fun ξ hξ => hUanti hξ⟩)
  set m := min (min q₀ (θ * U 0)) p with hmdef
  have hm0 : 0 < m := lt_min (lt_min hq₀ (mul_pos hθ (hUb 0).1)) hp
  have hm1 : m ≤ q₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hm2 : m ≤ θ * U 0 := (min_le_left _ _).trans (min_le_right _ _)
  have hm3 : m ≤ p := min_le_right _ _
  set e := m / (2 * (1 + θ)) with hedef
  have he0 : 0 < e := by positivity
  have he1 : (1 + θ) * e = m / 2 := by rw [hedef]; field_simp
  have hel : e ≤ m / 2 := by have := mul_nonneg hθ.le he0.le; linarith
  obtain ⟨ξ₁', hξ₁'⟩ := eventually_atBot.1
    ((hUm.eventually (lt_mem_nhds (show lvUStar a b - e < lvUStar a b by linarith))).and
      (hVm.eventually (gt_mem_nhds (show lvVStar a b < lvVStar a b + e by linarith))))
  set ξ₁ := min ξ₁' 0 with hξ₁def
  set ξm := max ξs ξ₁ with hξm
  refine ⟨p, q₀, θ, m, ξ₁, κ₀ * exp (-(lam * ξm)), hp, hq₀, hθ, hm0, by positivity, hUb, hVb,
    hA₁, hA₂, hB, fun ξ hξ => ?_, fun z hz => ?_⟩
  · obtain ⟨h1, h2⟩ := hξ₁' ξ (hξ.trans (min_le_left _ _))
    refine ⟨le_min (by linarith) ?_, by linarith⟩
    have h3 : (1 + θ) * (lvUStar a b - e) ≤ (1 + θ) * U ξ :=
      mul_le_mul_of_nonneg_left h1.le (by linarith)
    have h4 := mul_le_mul_of_nonneg_left hkU hθ.le
    linarith
  · have hez : exp (-(lam * z)) ≤ 1 := exp_le_one_iff.2 (by nlinarith)
    rcases le_or_gt ξs (z + ξ₁) with h | h
    · refine le_trans ?_ (htl _ h)
      rw [mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hκ₀.le
      have : lam * ξ₁ ≤ lam * ξm := mul_le_mul_of_nonneg_left (le_max_right _ _) hlam.le
      nlinarith
    · calc κ₀ * exp (-(lam * ξm)) * exp (-(lam * z)) ≤ κ₀ * exp (-(lam * ξm)) * 1 :=
            mul_le_mul_of_nonneg_left hez (by positivity)
        _ ≤ κ₀ * exp (-(lam * ξs)) := by
            rw [mul_one]
            refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hκ₀.le
            have : lam * ξs ≤ lam * ξm := mul_le_mul_of_nonneg_left (le_max_left _ _) hlam.le
            linarith
        _ ≤ U ξs := htl ξs le_rfl
        _ ≤ U (z + ξ₁) := hUanti h.le

/-- **Decay ahead of the enlarged pair of a slow-tail wave.** Let `(U, V)` be a strictly
monotone wave `(u⋆, v⋆) → (0, 1)` of speed `c > 0` with `U ξ ≥ κe^{−λξ}` for large `ξ`,
`c' > c`. If `(u, v)` is close to `(u⋆, v⋆)` on every cone `0 ≤ x ≤ σt` for large `t`,
`u ≤ Ce^{−λ(x − St)}` (some `C ≥ 0`, `S`), and `v ≥ 1 − p` on `x ≥ σ₀t` for large `t`, then
`u → 0` uniformly on `x ≥ (c' + ε₀)t`. -/
theorem slowPair_decay (hd : 0 < d) (hr : 0 < r) (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hb1 : b < 1) (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {c c' lam : ℝ} {U V : ℝ → ℝ}
    (hw : IsLVTravelingWave d r a b c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    (hc : 0 < c) (hcc : c < c') (hlam : 0 < lam)
    (htail : ∃ κ ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ → κ * exp (-(lam * ξ)) ≤ U ξ)
    (hcone : ∀ σ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ T : ℝ, ∀ τ, T ≤ τ → ∀ y, 0 ≤ y → y ≤ σ * τ →
      u τ y ≤ lvUStar a b + ε ∧ lvVStar a b - ε ≤ v τ y)
    (hexp : ∃ C S : ℝ, 0 ≤ C ∧ ∀ τ, 0 ≤ τ → ∀ y, u τ y ≤ C * exp (-(lam * (y - S * τ))))
    (hfar : ∀ p > (0 : ℝ), ∃ σ₀ T₀ : ℝ, ∀ τ, T₀ ≤ τ → ∀ y, σ₀ * τ ≤ y → 1 - p ≤ v τ y) :
    ∀ ε₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ T : ℝ, ∀ τ, T ≤ τ → ∀ y, (c' + ε₀) * τ ≤ y →
      u τ y ≤ δ := by
  obtain ⟨p, q₀, θ, m, ξ₁, κ, hp, hq₀, hθ, hm0, hκ, hUb, hVb, hA₁, hA₂, hB, hlow,
    hUlow⟩ := slowPair_prep hr ha0 ha1 hb0 hb1 hw hmono hc hcc hlam htail
  set L := lam with hLdef
  have hUp := hw.2.2.2.2.2.2.1
  obtain ⟨C, S, hC, hCexp⟩ := hexp
  obtain ⟨σ₀, T₀, hfarT⟩ := hfar p hp
  set σ := max (max (S + 1) σ₀) 1 with hσdef
  have hσ0 : 0 < σ := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hσS : S + 1 ≤ σ := (le_max_left _ _).trans (le_max_left _ _)
  have hσσ₀ : σ₀ ≤ σ := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨Tc, hTc⟩ := hcone σ hσ0 (m / 2) (by positivity)
  set T₁ := max (max Tc T₀) (max (C / (κ * L)) 1) with hT₁def
  have hT1 : 1 ≤ T₁ := (le_max_right _ _).trans (le_max_right _ _)
  have hTc1 : Tc ≤ T₁ := (le_max_left _ _).trans (le_max_left _ _)
  have hT01 : T₀ ≤ T₁ := (le_max_right _ _).trans (le_max_left _ _)
  have hCκ : C / (κ * L) ≤ T₁ := (le_max_left _ _).trans (le_max_right _ _)
  set Y := (σ - c') * T₁ - ξ₁ with hYdef
  have hc'0 : 0 < c' := by linarith
  have h0 : ∀ x, 0 ≤ x →
      u T₁ x ≤ min (U (x - c' * T₁ - Y) + q₀) ((1 + θ) * U (x - c' * T₁ - Y)) ∧
        V (x - c' * T₁ - Y) - p ≤ v T₁ x := by
    intro x hx
    have eξ : x - c' * T₁ - Y = (x - σ * T₁) + ξ₁ := by rw [hYdef]; ring
    rcases le_or_gt x (σ * T₁) with hxσ | hxσ
    · obtain ⟨h1, h2⟩ := hlow (x - c' * T₁ - Y) (by rw [eξ]; linarith)
      obtain ⟨h3, h4⟩ := hTc T₁ hTc1 x hx hxσ
      exact ⟨by linarith, by linarith⟩
    · have hz : 0 ≤ x - σ * T₁ := by linarith
      have hUx := hUlow _ hz
      rw [← eξ] at hUx
      have hCκ' : C ≤ κ * exp (L * T₁) := by
        have h1 : C ≤ κ * (L * T₁) := by
          rw [div_le_iff₀ (mul_pos hκ hlam)] at hCκ; linarith
        have h2 : L * T₁ ≤ exp (L * T₁) := by
          have := add_one_le_exp (L * T₁)
          linarith
        exact h1.trans (mul_le_mul_of_nonneg_left h2 hκ.le)
      have hu : u T₁ x ≤ U (x - c' * T₁ - Y) := by
        refine (hCexp T₁ (by linarith) x).trans (le_trans ?_ hUx)
        have h5 : 0 ≤ L * T₁ * (σ - S - 1) :=
          mul_nonneg (mul_nonneg hlam.le (by linarith)) (by linarith)
        calc C * exp (-(L * (x - S * T₁)))
            ≤ κ * exp (L * T₁) * exp (-(L * (x - S * T₁))) :=
              mul_le_mul_of_nonneg_right hCκ' (exp_pos _).le
          _ = κ * exp (L * T₁ + -(L * (x - S * T₁))) := by rw [mul_assoc, ← exp_add]
          _ ≤ κ * exp (-(L * (x - σ * T₁))) :=
              mul_le_mul_of_nonneg_left (exp_le_exp.2 (by linarith [h5])) hκ.le
      have hUpos := (hUb (x - c' * T₁ - Y)).1
      refine ⟨le_min (by linarith) (by linarith [mul_pos hθ hUpos]), ?_⟩
      have h6 := hfarT T₁ hT01 x
        (by linarith [mul_le_mul_of_nonneg_right hσσ₀ (by linarith : (0 : ℝ) ≤ T₁)])
      linarith [(hVb (x - c' * T₁ - Y)).2]
  have hbdry : ∀ t, T₁ ≤ t →
      u t 0 ≤ min (U (0 - c' * t - Y) + q₀) ((1 + θ) * U (0 - c' * t - Y)) ∧
        V (0 - c' * t - Y) - p ≤ v t 0 := by
    intro t ht
    have h5 := mul_le_mul_of_nonneg_left ht hc'0.le
    have h6 : 0 ≤ σ * T₁ := mul_nonneg hσ0.le (by linarith)
    obtain ⟨h1, h2⟩ := hlow (0 - c' * t - Y) (by rw [hYdef]; linarith)
    obtain ⟨h3, h4⟩ := hTc t (hTc1.trans ht) 0 le_rfl
      (mul_nonneg hσ0.le (by linarith))
    exact ⟨by linarith, by linarith⟩
  have key := lvClassical_le_enlargedPair hd hr ha0.le hb0.le hu₀I hv₀I hsol hw.1 hw.2.1 hp.le
    hq₀.le hθ.le hUb hVb hA₁ hA₂ hB (T := T₁) (Y := Y) (by linarith) (X := fun _ => 0)
    continuous_const h0 hbdry
  intro ε₀ hε₀ δ hδ
  obtain ⟨Z, hZ⟩ := eventually_atTop.1
    (hUp.eventually (gt_mem_nhds (show (0 : ℝ) < δ / (1 + θ) by positivity)))
  refine ⟨max T₁ ((Z + Y) / ε₀), fun τ hτ y hy => ?_⟩
  have hτ1 : T₁ ≤ τ := (le_max_left _ _).trans hτ
  have hτ2 : Z + Y ≤ ε₀ * τ := by
    have := (le_max_right _ _).trans hτ
    rwa [div_le_iff₀ hε₀, mul_comm] at this
  have hy0 : 0 ≤ y := le_trans (mul_nonneg (by linarith) (by linarith)) hy
  have k := (key τ hτ1 y hy0).1
  have hU := hZ (y - c' * τ - Y) (by linarith)
  rw [lt_div_iff₀ (by linarith)] at hU
  exact (k.trans (min_le_right _ _)).trans (by linarith)

end LiuLiuLam.Internal.PartII

end
