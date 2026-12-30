/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.IsLVClassicalSolution
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.IMidStrip

/-!
# The strip comparison behind the front of `v` (exponentially decaying data)

Tool for Q. Liu, S. Liu, K.-Y. Lam II, Theorem 1.3. The enlarged wave pair
`(Ū, V̲) = (min(U + q₀, (1 + θ)U), V − p)` travelling at speed `c'` with
`ξ = x − c't − (c_F − c')T` lies above `u` and below `v` on the moving strip
`{t ≥ T, c_L t ≤ x ≤ c_F T + σ(t − T)}` once the order holds at `t = T` and on the two curves.
The order there is checked from:
* bounds `u ≤ k₁ + e`, `v ≥ k₂ − e` on the cone `c_L t ≤ x ≤ c_F t` (where `Ū ≥ k₁ + g`,
  `V ≤ k₂ + p/2`, `e ≤ min(g, p/2)`);
* the invasion of `v`, `|u| + |v − 1| ≤ e` on `(s + ε₂)t < x < (S − ε₂)t`;
* the KPP barrier `u ≤ e^{Λx₀ − Λ(x − σ_Λt)}`, `Λσ_Λ = Λ² + 1`, against `U ≥ ke^{−λξ}`, with
  `Λσ − Λ² − 1 − λ(σ − c') > 0`.
With `λ² − cλ + 1 − a = 0`, `c ≤ c'`, the last quantity is
`(Λ − λ)(σ − Λ − λ) − a + λ(c' − c)`, positive for `σ` close to `S` when
`(Λ − λ)(S − Λ − λ) > a` (`exists_midExponents`).

## Main statements

* `LiuLiuLam.Internal.PartII.exists_midExponents`
* `LiuLiuLam.Internal.PartII.midZone_compare`
-/

public section

namespace LiuLiuLam.Internal.PartII

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  LiuLiuLam.Internal.PartI

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **Choice of the speeds.** With `λ² − cλ + 1 − a = 0`, `c ≤ c' < s < S`, `λ ≤ Λ` and
`(Λ − λ)(S − Λ − λ) > a`: `σ ∈ (s, S)`, `σ_Λ = Λ + 1/Λ` and `c_F ∈ (max(s, σ_Λ), σ)` with
`Λσ − Λ² − 1 − λ(σ − c') > 0`. -/
theorem exists_midExponents {a c cp lm S s Λ : ℝ} (ha₀ : 0 < a) (hlm0 : 0 < lm)
    (hchar : lm ^ 2 - c * lm + (1 - a) = 0) (hccp : c ≤ cp) (hcps : cp < s) (hsS : s < S)
    (hΛ0 : 0 < Λ) (hΛlm : lm ≤ Λ) (hkey : a < (Λ - lm) * (S - Λ - lm)) :
    ∃ σ σΛ cF : ℝ, Λ * σΛ = Λ ^ 2 + 1 ∧ s < σ ∧ σ < S ∧ s < cF ∧
      σΛ < cF ∧ cF < σ ∧ 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - cp) := by
  obtain ⟨K, hK⟩ : ∃ K, K = Λ - lm := ⟨_, rfl⟩
  rw [← hK] at hkey
  have hK0 : 0 < K := by
    rcases (show 0 ≤ K by linarith).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hkey; linarith
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = K * (S - Λ - lm) - a := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by linarith
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = max ((s + S) / 2) (S - δ / (2 * K)) := ⟨_, rfl⟩
  have hσs : s < σ := by rw [hσ]; linarith [le_max_left ((s + S) / 2) (S - δ / (2 * K))]
  have hσS : σ < S := by
    rw [hσ]
    have : 0 < δ / (2 * K) := by positivity
    exact max_lt (by linarith) (by linarith)
  have hσK : K * (S - σ) ≤ δ / 2 := by
    have h1 : S - δ / (2 * K) ≤ σ := by rw [hσ]; exact le_max_right _ _
    have h2 : K * (S - σ) ≤ K * (δ / (2 * K)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK0.le
    have e : K * (δ / (2 * K)) = δ / 2 := by field_simp
    linarith
  have hbr : 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - cp) := by
    have e : Λ * σ - Λ ^ 2 - 1 - lm * (σ - cp) =
        K * (S - Λ - lm) - K * (S - σ) - a + lm * (cp - c) := by
      rw [hK]; linear_combination (-1 : ℝ) * hchar
    have h2 : 0 ≤ lm * (cp - c) := mul_nonneg hlm0.le (by linarith)
    rw [e]; linarith
  obtain ⟨σΛ, hσΛ⟩ : ∃ σΛ, σΛ = Λ + 1 / Λ := ⟨_, rfl⟩
  have hΛσΛ : Λ * σΛ = Λ ^ 2 + 1 := by rw [hσΛ]; field_simp
  have hσΛσ : σΛ < σ := by
    have h1 : 0 < lm * (σ - cp) := mul_pos hlm0 (by linarith)
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hΛ0.le
    linarith
  have hmx2 := max_lt hσs hσΛσ
  refine ⟨σ, σΛ, (max s σΛ + σ) / 2, hΛσΛ, hσs, hσS,
    by linarith [le_max_left s σΛ], by linarith [le_max_right s σΛ], by linarith, hbr⟩

/-- **The comparison on the strip** `{t ≥ T, c_L t ≤ x ≤ c_F T + σ(t − T)}`, the invasion zone
of `v` being `(s + ε₂)t < x < (S − ε₂)t`. -/
theorem midZone_compare (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {U V : ℝ → ℝ}
    (hU2 : ContDiff ℝ 2 U) (hV2 : ContDiff ℝ 2 V) {cp p q₀ θ : ℝ}
    (hq₀ : 0 ≤ q₀) (hθ : 0 ≤ θ)
    (hUb : ∀ ξ, 0 < U ξ ∧ U ξ + q₀ ≤ 1) (hVb : ∀ ξ, p < V ξ ∧ V ξ ≤ 1)
    (hA₁ : ∀ ξ, q₀ ≤ θ * U ξ → deriv (deriv U) ξ + cp * deriv U ξ +
      (U ξ + q₀) * (1 - (U ξ + q₀) - a * (V ξ - p)) ≤ 0)
    (hA₂ : ∀ ξ, θ * U ξ ≤ q₀ → (1 + θ) * deriv (deriv U) ξ + cp * ((1 + θ) * deriv U ξ) +
      (1 + θ) * U ξ * (1 - (1 + θ) * U ξ - a * (V ξ - p)) ≤ 0)
    (hB : ∀ ξ, 0 ≤ d * deriv (deriv V) ξ + cp * deriv V ξ +
      r * (V ξ - p) * (1 - (V ξ - p) - b * min (U ξ + q₀) ((1 + θ) * U ξ)))
    {s S cL cF σ Λ lm σΛ x₀ k T ε₂ ξ₁ ξ₂ ξm k₁ k₂ g e : ℝ}
    (hT0 : 0 < T) (hcLcp : cL ≤ cp) (hcLcF : cL ≤ cF) (hσa : s + ε₂ ≤ σ) (hσb : σ ≤ S - ε₂)
    (hcFS : cF < S - ε₂)
    (hΛlm : 0 ≤ Λ - lm) (hΛσΛ : Λ * σΛ = Λ ^ 2 + 1)
    (hbr : 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - cp))
    (hTa : Λ * x₀ - Real.log k + (Λ - lm) * |ξm| ≤ Λ * (cF - σΛ) * T)
    (hTb : |ξm| + 1 ≤ (cF - s - ε₂) * T) (hTc : |ξm| + 1 ≤ (cF - cL) * T)
    (hbar : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀ - Λ * (x - σΛ * t)))
    (hk0 : 0 < k) (hk : ∀ ξ, ξm ≤ ξ → k * exp (-(lm * ξ)) ≤ U ξ)
    (hξm1 : ξm ≤ ξ₁) (hξm2 : ξm ≤ ξ₂)
    (hξ₁ : ∀ ξ, ξ ≤ ξ₁ → k₁ + g ≤ min (U ξ + q₀) ((1 + θ) * U ξ))
    (hξ₂ : ∀ ξ, ξ ≤ ξ₂ → V ξ ≤ k₂ + p / 2) (heg : e ≤ g) (hep : e ≤ p / 2) (hp : 0 ≤ p)
    (hk₁ : 0 ≤ k₁)
    (hcone : ∀ t, T ≤ t → ∀ x, cL * t ≤ x → x ≤ cF * t → u t x ≤ k₁ + e ∧ k₂ - e ≤ v t x)
    (hinv : ∀ t, T ≤ t → ∀ x, (s + ε₂) * t < x → x < (S - ε₂) * t →
      |u t x| + |v t x - 1| ≤ e) :
    ∀ t, T ≤ t → ∀ x, cL * t ≤ x → x ≤ cF * T + σ * (t - T) →
      u t x ≤ min (U (x - cp * t - (cF - cp) * T) + q₀)
        ((1 + θ) * U (x - cp * t - (cF - cp) * T)) ∧
        V (x - cp * t - (cF - cp) * T) - p ≤ v t x := by
  have hξmabs : -|ξm| ≤ ξm := neg_abs_le ξm
  have hlogk : ∀ z : ℝ, k * exp (-(lm * z)) = exp (Real.log k - lm * z) := by
    intro z; rw [exp_sub, exp_log hk0, exp_neg]; field_simp
  -- the barrier gives `u ≤ Ū(ξ)` beyond `ξm`
  have hbarU : ∀ t, 0 ≤ t → ∀ x, ξm ≤ x - cp * t - (cF - cp) * T →
      Λ * x₀ - Λ * (x - σΛ * t) ≤ Real.log k - lm * (x - cp * t - (cF - cp) * T) →
      u t x ≤ min (U (x - cp * t - (cF - cp) * T) + q₀)
        ((1 + θ) * U (x - cp * t - (cF - cp) * T)) := by
    intro t ht x hξ hexp
    have h1 := (hbar t ht x).trans (exp_le_exp.2 hexp)
    rw [← hlogk] at h1
    have h2 := h1.trans (hk _ hξ)
    have hU0 := (hUb (x - cp * t - (cF - cp) * T)).1
    have hθU := mul_nonneg hθ hU0.le
    exact le_min (by linarith) (by linarith)
  have hXlow : ∀ t, T ≤ t → (s + ε₂) * t < cF * T + σ * (t - T) := by
    intro t ht
    have h2 := mul_nonneg (show 0 ≤ σ - s - ε₂ by linarith) (show 0 ≤ t - T by linarith)
    have : 0 ≤ |ξm| := abs_nonneg _
    linarith
  have hXup : ∀ t, T ≤ t → cF * T + σ * (t - T) < (S - ε₂) * t := by
    intro t ht
    have h1 := mul_pos (show 0 < S - ε₂ - cF by linarith) hT0
    have h2 := mul_nonneg (show 0 ≤ S - ε₂ - σ by linarith) (show 0 ≤ t - T by linarith)
    linarith
  refine lvClassical_le_enlargedPair_strip hd hr ha hb hu₀I hv₀I hsol hU2 hV2 hq₀ hθ hUb hVb
    hA₁ hA₂ hB (T := T) (Y := (cF - cp) * T) hT0.le (X₁ := fun t => cL * t)
    (X₂ := fun t => cF * T + σ * (t - T)) (by fun_prop) (by fun_prop) ?_ ?_ ?_
  · intro x hx1 hx2
    have hx2' : x ≤ cF * T := by simpa using hx2
    have hξ : x - cp * T - (cF - cp) * T = x - cF * T := by ring
    rw [hξ]
    obtain ⟨hu, hv⟩ := hcone T le_rfl x hx1 hx2'
    refine ⟨?_, ?_⟩
    · by_cases h1 : x - cF * T ≤ ξ₁
      · exact hu.trans (by linarith [hξ₁ _ h1])
      · push Not at h1
        have := hbarU T hT0.le x (by rw [hξ]; linarith) (by
          rw [hξ]
          have hξa : -(x - cF * T) ≤ |ξm| := by linarith
          have h3 : (Λ - lm) * (-(x - cF * T)) ≤ (Λ - lm) * |ξm| :=
            mul_le_mul_of_nonneg_left hξa hΛlm
          linarith)
        rwa [hξ] at this
    · by_cases h1 : x - cF * T ≤ ξ₂
      · linarith [hξ₂ _ h1]
      · push Not at h1
        have hl : (s + ε₂) * T < x := by linarith
        have hr' : x < (S - ε₂) * T := by
          have := mul_pos (show 0 < S - ε₂ - cF by linarith) hT0
          linarith
        have hv1 := hinv T le_rfl x hl hr'
        have := abs_nonneg (u T x)
        have : 1 - e ≤ v T x := by
          have := neg_abs_le (v T x - 1); linarith
        linarith [(hVb (x - cF * T)).2]
  · intro t ht
    have ht0 : 0 ≤ t := by linarith
    have hξ : cL * t - cp * t - (cF - cp) * T ≤ ξm := by
      have h1 : (cL - cp) * t ≤ (cL - cp) * T :=
        mul_le_mul_of_nonpos_left ht (by linarith)
      linarith
    have hx2 : cL * t ≤ cF * t := mul_le_mul_of_nonneg_right hcLcF ht0
    obtain ⟨hu, hv⟩ := hcone t ht _ le_rfl hx2
    exact ⟨hu.trans (by linarith [hξ₁ _ (hξ.trans hξm1)]),
      by linarith [hξ₂ _ (hξ.trans hξm2)]⟩
  · intro t ht
    have hs : 0 ≤ t - T := by linarith
    have ht0 : 0 ≤ t := by linarith
    have hξ : cF * T + σ * (t - T) - cp * t - (cF - cp) * T = (σ - cp) * (t - T) := by ring
    have hv1 := hinv t ht _ (hXlow t ht) (hXup t ht)
    have := abs_nonneg (u t (cF * T + σ * (t - T)))
    have hvl : 1 - e ≤ v t (cF * T + σ * (t - T)) := by
      have := neg_abs_le (v t (cF * T + σ * (t - T)) - 1); linarith
    refine ⟨?_, by linarith [(hVb (cF * T + σ * (t - T) - cp * t - (cF - cp) * T)).2]⟩
    by_cases h1 : cF * T + σ * (t - T) - cp * t - (cF - cp) * T ≤ ξ₁
    · have hu : u t (cF * T + σ * (t - T)) ≤ e := by
        have := abs_nonneg (v t (cF * T + σ * (t - T)) - 1)
        have := le_abs_self (u t (cF * T + σ * (t - T)))
        linarith
      linarith [hξ₁ _ h1]
    · push Not at h1
      refine hbarU t ht0 _ (by linarith) ?_
      rw [hξ]
      have hXt : cF * T + σ * (t - T) - σΛ * t = (cF - σΛ) * T + (σ - σΛ) * (t - T) := by
        ring
      rw [hXt]
      have h2 := mul_nonneg hs hbr.le
      have h3 : 0 ≤ (Λ - lm) * |ξm| := mul_nonneg hΛlm (abs_nonneg _)
      have e1 : Λ * ((σ - σΛ) * (t - T)) =
          (t - T) * (Λ * σ - Λ ^ 2 - 1 - lm * (σ - cp)) + lm * ((σ - cp) * (t - T)) := by
        linear_combination (T - t) * hΛσΛ
      have e2 : Λ * ((cF - σΛ) * T + (σ - σΛ) * (t - T)) =
          Λ * (cF - σΛ) * T + Λ * ((σ - σΛ) * (t - T)) := by ring
      rw [e2, e1]
      linarith

end LiuLiuLam.Internal.PartII

end
