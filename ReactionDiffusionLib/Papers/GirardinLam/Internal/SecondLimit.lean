/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVComparison
public import ReactionDiffusionLib.Papers.GirardinLam.CNlp
public import ReactionDiffusionLib.Papers.GirardinLam.FSpeed
public import ReactionDiffusionLib.Papers.GirardinLam.Internal.SlowTailDeltaWave
public import ReactionDiffusionLib.LVTravelingWaves.IsLVTravelingWave
import ReactionDiffusionLib.Papers.GirardinLam.Internal.ExpBarriers
import ReactionDiffusionLib.Papers.GirardinLam.Internal.WaveSuperPair
import ReactionDiffusionLib.Papers.GirardinLam.Internal.VInvasion
import ReactionDiffusionLib.Papers.GirardinLam.Internal.FSpeedFacts
import ReactionDiffusionLib.Competition.Internal.Wave.NonnegWave

/-!
# Proposition 1.5 and the second limit of Theorems 1.1(2)–(3)

L. Girardin, K.-Y. Lam, *Invasion of open space by two competitors*, Proc. London Math. Soc. 2019
(arXiv:1803.00454v5), Proposition 1.5 and §3.2.2 ("It remains to verify that the quantity
`c̄ = inf {0 < c < 2√(rd) | lim sup_{ct ≤ x ≤ (2√(rd)+c)t/2} (|u| + |v − 1|) = 0}` satisfies
`c̄ ≤ c⋆`").

Statement (`secondLimit`; the range condition is the hypothesis `hf`): if `2√(rd) > 2`,
some nonnegative wave has speed `c' < c₀`, and `f(c₀') < 2√(rd)` is possible below `c₀`, then
`(u, v) → (0, 1)` uniformly on `c₀t < x < (2√(rd) − ε)t`.

Lean route (our route differs from the paper's §4.4). Fix `c ∈ (c', c₀)` with `f(c) < 2√(rd)` and a
small `δ > 0`; take the slow-tail `F_δ` wave `(φ, ψ)` of speed `c` (`SlowTailDeltaWave`) and
`λ = λ_δ(c)`, `A = (1 − 2δ)a − δ`, `Λ = λ + √A`, `σ ∈ (max(2, 2λ + 2√A), 2√(rd))`.
* `u ≤ e^{Λx₀} e^{−Λ(x − (Λ + 1/Λ)t)}` (`u_le_exp_rate`, a KPP barrier for every rate `Λ`);
* the super-pair `(min(1, φ(x − ct − Y)), max(0, ψ(x − ct − Y) − ε₁))` of `WaveSuperPair`
  on `{x ≤ c₂T + σ(t − T)}`, `c₂ ∈ (max(2, Λ + 1/Λ), σ)`, `Y = (c₂ − c)T`, `T` large;
* the order at `t = T` and on the boundary comes from the barrier (the exponent identity
  `Λσ − Λ² − 1 − λ(σ − c) = √A(σ − 2λ − 2√A) > 0`) and from Proposition 3.1(1)
  (`v_invasion`: `v ≥ 1 − 2δ` on `(2 + ε₂)t < x < (2√(rd) − ε₂)t`).
This replaces the paper's whole-line super-solution (`w̄_δ`, `θ_δ`, `ω_δ`,
Lemmas 4.5, 4.10, 4.12, 4.14)
and the relation `Λ_δ(c₂^δ, c₁^δ) = Λ(c₂, 2√(rd))`.

## Main statements

* `GirardinLam.Internal.u_le_exp_rate`
* `GirardinLam.Internal.secondLimit`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- **KPP barrier with any rate**: `u ≤ e^{Λx₀} e^{−Λ(x − (Λ + 1/Λ)t)}` for every `Λ > 0`, when
`u₀` is supported in `(−∞, x₀]`. -/
theorem u_le_exp_rate (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v)
    (hsupp : ∃ x₀, tsupport u₀ ⊆ Iic x₀) :
    ∃ x₀ : ℝ, ∀ Λ > (0 : ℝ), ∀ t, 0 ≤ t → ∀ x,
      u t x ≤ exp (Λ * x₀) * exp (-(Λ * (x - (Λ + 1 / Λ) * t))) := by
  obtain ⟨x₀, hx₀⟩ := hsupp
  obtain ⟨hU, -, hUeq, -⟩ := lvClassical_hasC21 hsol
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  refine ⟨x₀, fun Λ hΛ t ht x => ?_⟩
  have hchar : 0 ≤ Λ * (Λ + 1 / Λ) - 1 * Λ ^ 2 - 1 := by
    have : Λ * (1 / Λ) = 1 := by field_simp
    nlinarith
  have key := le_expBarrier (D := 1) (ρ := 1) (lam := Λ) (c := Λ + 1 / Λ) (A := exp (Λ * x₀))
    (K := a) one_pos zero_le_one (exp_pos _).le hchar hU hsol.1
    (e := fun p => a * v p.1 p.2)
    (fun p hp => by
      rw [hUeq p hp]; change _ = 1 * u p.1 p.2 * (1 - u p.1 p.2 - a * v p.1 p.2); ring)
    (fun p hp => by
      have h1 := hmem p.1 (le_of_lt hp.1) p.2
      exact ⟨mul_nonneg ha h1.2.1, by nlinarith [h1.2.2]⟩)
    (fun p hp => ⟨(hmem p.1 hp p.2).1.1, (hmem p.1 hp p.2).1.2⟩)
    (fun y => by
      change u 0 y ≤ _
      rw [(hsol.2.2.2.2.2.1 y).1]
      by_cases hy : y ≤ x₀
      · have h1 : 1 ≤ exp (Λ * x₀) * exp (-(Λ * y)) := by
          rw [← exp_add]; exact one_le_exp (by nlinarith)
        exact (hu₀I y).2.trans h1
      · have : u₀ y = 0 := image_eq_zero_of_notMem_tsupport fun h => hy (hx₀ h)
        rw [this]; positivity) t ht x
  exact key

/-- An antitone function with `κ e^{−λξ} ≤ φ(ξ)` on `[ξs, ∞)` satisfies `k e^{−λξ} ≤ φ(ξ)` on
every `[ξ₁, ∞)`, for some `k > 0`. -/
theorem exists_exp_lower_of_antitone {φ : ℝ → ℝ} (hφ : Antitone φ) {κ lm ξs : ℝ} (hκ : 0 < κ)
    (hlm : 0 ≤ lm) (h : ∀ ξ, ξs ≤ ξ → κ * exp (-(lm * ξ)) ≤ φ ξ) (ξ₁ : ℝ) :
    ∃ k > (0 : ℝ), ∀ ξ, ξ₁ ≤ ξ → k * exp (-(lm * ξ)) ≤ φ ξ := by
  set m := max ξs ξ₁ with hm
  refine ⟨κ * exp (-(lm * (m - ξ₁))), by positivity, fun ξ hξ => ?_⟩
  have hk : κ * exp (-(lm * (m - ξ₁))) ≤ κ := by
    have : exp (-(lm * (m - ξ₁))) ≤ 1 := exp_le_one_iff.2 (by
      have : 0 ≤ m - ξ₁ := by rw [hm]; linarith [le_max_right ξs ξ₁]
      nlinarith)
    nlinarith
  by_cases hξm : m ≤ ξ
  · exact (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans
      (h ξ ((le_max_left _ _).trans hξm))
  · push Not at hξm
    have h1 := h m (le_max_left _ _)
    have h2 := hφ hξm.le
    have e : κ * exp (-(lm * (m - ξ₁))) * exp (-(lm * ξ)) ≤ κ * exp (-(lm * m)) := by
      rw [mul_assoc, ← exp_add]
      apply mul_le_mul_of_nonneg_left _ hκ.le
      apply exp_le_exp.2
      nlinarith
    linarith

/-- A speed `c ∈ (c', c₀)` with `f(c) < 2√(rd)`, under the hypothesis of Proposition 1.5 in the
form `hf`. -/
theorem exists_speed_fSpeed_lt (ha₁ : a < 1) {c' c₀ : ℝ} (hc'c₀ : c' < c₀)
    (hc' : 2 * Real.sqrt (1 - a) ≤ c') (hrd : 2 < 2 * Real.sqrt (r * d))
    (hf : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨ cNlp d r a < c₀) :
    ∃ c, c' < c ∧ c < c₀ ∧ fSpeed a c < 2 * Real.sqrt (r * d) := by
  by_cases hS : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d)
  · refine ⟨(c' + c₀) / 2, by linarith, by linarith, ?_⟩
    have h := fSpeed_strictAntiOn ha₁ (Set.mem_Ici.2 le_rfl)
      (Set.mem_Ici.2 (show 2 * Real.sqrt (1 - a) ≤ (c' + c₀) / 2 by linarith))
      (show 2 * Real.sqrt (1 - a) < (c' + c₀) / 2 by linarith)
    rw [fSpeed_critical ha₁.le] at h
    linarith
  · push Not at hS
    have hN : cNlp d r a < c₀ := hf.resolve_left (not_le.2 hS)
    refine ⟨(max c' (cNlp d r a) + c₀) / 2, by linarith [le_max_left c' (cNlp d r a)],
      by linarith [max_lt hc'c₀ hN], ?_⟩
    exact fSpeed_lt_of_cNlp_lt ha₁ hrd.le hS.le
      (by linarith [le_max_right c' (cNlp d r a), max_lt hc'c₀ hN])

/-- Choice of `δ` for the proof of `secondLimit`. -/
theorem exists_good_delta (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    {c' c S η : ℝ} (hc'c : c' < c) (hc' : 2 * Real.sqrt (1 - a) ≤ c')
    (hnn : ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧ ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hfc : fSpeed a c < S) (hη : 0 < η) :
    ∃ δ, 0 < δ ∧ δ < 1 / 2 ∧ 8 * δ ≤ η ∧ 0 < (1 - 2 * δ) * a - δ ∧
      2 * deltaLam a δ c + 2 * Real.sqrt ((1 - 2 * δ) * a - δ) < S ∧
      4 * (1 + δ - (1 - 2 * δ) * a) ≤ c ^ 2 ∧
      ∃ φ ψ : ℝ → ℝ, IsLVDeltaWave d r a b δ c φ ψ ∧
        (∀ ξ, deriv φ ξ < 0 ∧ 0 < deriv ψ ξ) ∧
        (∀ ξ, 0 < φ ξ ∧ φ ξ < 1 + δ ∧ 0 < ψ ξ ∧ ψ ξ < 1 - 2 * δ) ∧
        ∃ κ C ξs : ℝ, 0 < κ ∧ ∀ ξ, ξs ≤ ξ →
          κ * Real.exp (-(deltaLam a δ c * ξ)) ≤ φ ξ ∧
            φ ξ ≤ C * Real.exp (-(deltaLam a δ c * ξ)) := by
  have h1 := exists_slowTail_lvDeltaWave hd hr ha₀ ha₁ hb hc'c hnn
  set g : ℝ → ℝ := fun δ => 2 * deltaLam a δ c + 2 * Real.sqrt ((1 - 2 * δ) * a - δ) with hg
  have hgc : Continuous g :=
    (continuous_const.mul (continuous_deltaLam a c)).add
      (continuous_const.mul (Real.continuous_sqrt.comp (by fun_prop)))
  have hg0 : g 0 = fSpeed a c := by
    simp only [hg, fSpeed, deltaLam, mul_zero, sub_zero, add_zero, one_mul]
    ring
  have h2 : ∀ᶠ δ in 𝓝 (0 : ℝ), g δ < S :=
    hgc.continuousAt.eventually (gt_mem_nhds (by rw [hg0]; exact hfc))
  have h3 : ∀ᶠ δ in 𝓝 (0 : ℝ), 0 < (1 - 2 * δ) * a - δ := by
    have hc : Continuous fun δ : ℝ => (1 - 2 * δ) * a - δ := by fun_prop
    exact hc.continuousAt.eventually (lt_mem_nhds (by simpa using ha₀))
  have hc2 : 4 * (1 - a) < c ^ 2 := by
    have hs : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
    have hs0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
    nlinarith
  have h4 : ∀ᶠ δ in 𝓝 (0 : ℝ), 4 * (1 + δ - (1 - 2 * δ) * a) < c ^ 2 := by
    have hc : Continuous fun δ : ℝ => 4 * (1 + δ - (1 - 2 * δ) * a) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simpa using hc2))
  have h5 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < η / 8 := gt_mem_nhds (by positivity)
  have h6 : ∀ᶠ δ in 𝓝 (0 : ℝ), δ < 1 / 2 := gt_mem_nhds (by norm_num)
  have h7 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), g δ < S ∧ 0 < (1 - 2 * δ) * a - δ ∧
      4 * (1 + δ - (1 - 2 * δ) * a) < c ^ 2 ∧ δ < η / 8 ∧ δ < 1 / 2 :=
    nhdsWithin_le_nhds (h2.and (h3.and (h4.and (h5.and h6))))
  have h8 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  obtain ⟨δ, hw, ⟨hgδ, hAδ, hKδ, hηδ, hδ2⟩, hδ0⟩ := (h1.and (h7.and h8)).exists
  exact ⟨δ, hδ0, hδ2, by linarith, hAδ, hgδ, hKδ.le, hw⟩

/-- **Proposition 1.5 and the second limit of Theorem 1.1(2)–(3)** (`secondLimit`):
for `2√(rd) > 2`, if some nonnegative wave has speed `< c₀` and either
`2(√(1 − a) + √a) ≤ 2√(rd)` or `c_nlp < c₀`, then `(u, v) → (0, 1)` uniformly on
`c₀t < x < (2√(rd) − ε)t`. -/
theorem secondLimit (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1) (hb : 1 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) (hu₀supp : ∃ x₀, tsupport u₀ ⊆ Iic x₀)
    (hv₀ne : v₀ ≠ 0) (hrd : 2 < 2 * Real.sqrt (r * d)) {c₀ : ℝ}
    (hw : ∃ c' < c₀, ∃ U V : ℝ → ℝ, IsLVTravelingWave d r a b c' U V ∧
      ∀ ξ, 0 ≤ U ξ ∧ 0 ≤ V ξ)
    (hf : 2 * (Real.sqrt (1 - a) + Real.sqrt a) ≤ 2 * Real.sqrt (r * d) ∨ cNlp d r a < c₀) :
    ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∀ᶠ t in atTop, ∀ x, c₀ * t < x →
      x < (2 * Real.sqrt (r * d) - ε) * t → |u t x| + |v t x - 1| ≤ η := by
  intro ε hε η hη
  set S := 2 * Real.sqrt (r * d) with hS
  have hb0 : 0 < b := by linarith
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb0.le hu₀I hv₀I hsol
  have hvinv := v_invasion hd hr ha₀.le hb0 hu₀I hv₀I hsol hu₀supp hv₀ne
  by_cases hc₀2 : 2 < c₀
  · filter_upwards [hvinv (min ε (c₀ - 2)) (lt_min hε (by linarith)) η hη,
      eventually_ge_atTop 0] with t h ht x hx1 hx2
    apply h x
    · have : (2 + min ε (c₀ - 2)) * t ≤ c₀ * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_right ε (c₀ - 2)]) ht
      linarith
    · have : (S - ε) * t ≤ (S - min ε (c₀ - 2)) * t :=
        mul_le_mul_of_nonneg_right (by linarith [min_le_left ε (c₀ - 2)]) ht
      linarith
  push Not at hc₀2
  obtain ⟨c', hc'c₀, hnn'⟩ := hw
  have hc'a : 2 * Real.sqrt (1 - a) ≤ c' := by
    obtain ⟨U, V, hW, hn⟩ := hnn'
    exact Competition.Internal.Wave.lvWave_two_mul_sqrt_le ha₀ ha₁ hb0 hW hn
  have hsa0 : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨c, hc'c, hcc₀, hfc⟩ := exists_speed_fSpeed_lt ha₁ hc'c₀ hc'a hrd hf
  have hc0 : 0 < c := by linarith
  obtain ⟨δ, hδ0, hδ2, hδη, hA, hgδ, hK, φ, ψ, hW, hmono, hbds, κ, C, ξs, hκ, htail⟩ :=
    exists_good_delta hd hr ha₀ ha₁ hb hc'c hc'a hnn' hfc hη
  -- the exponents
  set lm := deltaLam a δ c with hlm
  set A := (1 - 2 * δ) * a - δ with hAdef
  have hchar := deltaLam_char hK
  rw [← hlm] at hchar
  have hlm0 : 0 < lm := deltaLam_pos (by have := mul_pos hδ0 ha₀; linarith) hc0
  set sA := Real.sqrt A with hsAdef
  have hsA : sA ^ 2 = A := Real.sq_sqrt hA.le
  have hsA0 : 0 < sA := Real.sqrt_pos.2 hA
  set Λ := lm + sA with hΛ
  have hΛ0 : 0 < Λ := by positivity
  set σ := (max 2 (2 * lm + 2 * sA) + S) / 2 with hσ
  have hσ2 : 2 < σ := by rw [hσ]; linarith [le_max_left 2 (2 * lm + 2 * sA), max_lt hrd hgδ]
  have hσl : 2 * lm + 2 * sA < σ := by
    rw [hσ]; linarith [le_max_right 2 (2 * lm + 2 * sA), max_lt hrd hgδ]
  have hσS : σ < S := by rw [hσ]; linarith [max_lt hrd hgδ]
  have hbr : 0 < Λ * σ - Λ ^ 2 - 1 - lm * (σ - c) := by
    have e : Λ * σ - Λ ^ 2 - 1 - lm * (σ - c) = sA * (σ - 2 * lm - 2 * sA) := by
      rw [hΛ]; linear_combination (-1 : ℝ) * hchar + hsA
    rw [e]
    exact mul_pos hsA0 (by linarith)
  set σΛ := Λ + 1 / Λ with hσΛ
  have hΛσΛ : Λ * σΛ = Λ ^ 2 + 1 := by rw [hσΛ]; field_simp
  have hσΛσ : σΛ < σ := by
    have h1 : 0 < lm * (σ - c) := mul_pos hlm0 (by linarith)
    by_contra hcon
    push Not at hcon
    have := mul_le_mul_of_nonneg_left hcon hΛ0.le
    linarith
  set c₂ := (max 2 σΛ + σ) / 2 with hc₂
  have hc₂2 : 2 < c₂ := by rw [hc₂]; linarith [le_max_left 2 σΛ, max_lt hσ2 hσΛσ]
  have hc₂Λ : σΛ < c₂ := by rw [hc₂]; linarith [le_max_right 2 σΛ, max_lt hσ2 hσΛσ]
  have hc₂σ : c₂ < σ := by rw [hc₂]; linarith [max_lt hσ2 hσΛσ]
  set ε₂ := min (min ((c₂ - 2) / 2) ((S - σ) / 2)) ε with hε₂
  have hε₂0 : 0 < ε₂ := lt_min (lt_min (by linarith) (by linarith)) hε
  have hε₂a : ε₂ ≤ (c₂ - 2) / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε₂b : ε₂ ≤ (S - σ) / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₂c : ε₂ ≤ ε := min_le_right _ _
  clear_value lm A sA Λ σ σΛ c₂ ε₂
  -- facts on the wave
  have hbδ : 1 ≤ deltaB b δ := (one_lt_deltaB hb hδ0.le hδ2).le
  obtain ⟨hφbot, hψbot⟩ := hW.tendsto_atBot hbδ
  have hφtop := hW.2.2.2.2.2.2.1
  have hψtop := hW.2.2.2.2.2.2.2
  have hφanti : StrictAnti φ := strictAnti_of_deriv_neg fun x => (hmono x).1
  have hψmono : StrictMono ψ := strictMono_of_deriv_pos fun x => (hmono x).2
  obtain ⟨ξst, hξst⟩ : ∃ ξst, ∀ ξ, ξ ≤ ξst → 1 ≤ φ ξ := by
    have := hφbot.eventually (lt_mem_nhds (show (1 : ℝ) < 1 + δ by linarith))
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  set ε₁ := min (min (δ / a) (2 * δ * ψ ξst)) (η / 4) with hε₁
  have hε₁0 : 0 < ε₁ :=
    lt_min (lt_min (by positivity) (by have := (hbds ξst).2.2.1; positivity)) (by positivity)
  have haε₁ : a * ε₁ ≤ δ := by
    have : ε₁ ≤ δ / a := (min_le_left _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ ha₀] at this; linarith
  have hε₁η : ε₁ ≤ η / 4 := min_le_right _ _
  have hεψ : ∀ ξ, φ ξ < 1 → ε₁ ≤ 2 * δ * ψ ξ := by
    intro ξ hξ
    have h1 : ξst < ξ := by
      by_contra hcon; push Not at hcon; linarith [hξst ξ hcon]
    have h2 := hψmono h1
    have : ε₁ ≤ 2 * δ * ψ ξst := (min_le_left _ _).trans (min_le_right _ _)
    exact this.trans (mul_le_mul_of_nonneg_left h2.le (by positivity))
  obtain ⟨ξε, hξε⟩ : ∃ ξε, ∀ ξ, ξ ≤ ξε → ψ ξ ≤ ε₁ := by
    have := hψbot.eventually (gt_mem_nhds hε₁0)
    obtain ⟨z, hz⟩ := eventually_atBot.1 this
    exact ⟨z, fun ξ hξ => (hz ξ hξ).le⟩
  obtain ⟨k, hk0, hk⟩ := exists_exp_lower_of_antitone hφanti.antitone hκ hlm0.le
    (fun ξ hξ => (htail ξ hξ).1) ξst
  obtain ⟨Ξ, hΞ⟩ : ∃ Ξ, ∀ ξ, Ξ ≤ ξ → φ ξ ≤ η / 4 ∧ 1 - 2 * δ - η / 4 ≤ ψ ξ := by
    have h1 := hφtop.eventually (gt_mem_nhds (show (0 : ℝ) < η / 4 by positivity))
    have h2 := hψtop.eventually (lt_mem_nhds (show 1 - 2 * δ - η / 4 < 1 - 2 * δ by linarith))
    obtain ⟨z, hz⟩ := eventually_atTop.1 (h1.and h2)
    exact ⟨z, fun ξ hξ => ⟨(hz ξ hξ).1.le, (hz ξ hξ).2.le⟩⟩
  -- the barriers
  obtain ⟨x₀, hx₀⟩ := u_le_exp_rate hd hr ha₀.le hb0.le hu₀I hv₀I hsol hu₀supp
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hvinv ε₂ hε₂0 (2 * δ) (by positivity))
  set Ta := (Λ * x₀ - Real.log k + (Λ - lm) * |ξst|) / (Λ * (c₂ - σΛ)) with hTa
  set Tb := (|ξε| + 1) / (c₂ - 2 - ε₂) with hTb
  set T := max (max T₁ 1) (max Ta Tb) with hT
  have hT1 : 1 ≤ T := (le_max_right _ _).trans (le_max_left _ _)
  have hTT₁ : T₁ ≤ T := (le_max_left _ _).trans (le_max_left _ _)
  have hTa' : Λ * x₀ - Real.log k + (Λ - lm) * |ξst| ≤ Λ * (c₂ - σΛ) * T := by
    have hpos : 0 < Λ * (c₂ - σΛ) := mul_pos hΛ0 (by linarith)
    have : Ta ≤ T := (le_max_left _ _).trans (le_max_right _ _)
    rw [hTa, div_le_iff₀ hpos] at this
    linarith
  have hTb' : |ξε| + 1 ≤ (c₂ - 2 - ε₂) * T := by
    have hpos : 0 < c₂ - 2 - ε₂ := by linarith
    have : Tb ≤ T := (le_max_right _ _).trans (le_max_right _ _)
    rw [hTb, div_le_iff₀ hpos] at this
    linarith
  clear_value T
  have hT0 : 0 < T := by linarith
  -- the comparison
  set Y := (c₂ - c) * T with hY
  set X : ℝ → ℝ := fun t => c₂ * T + σ * (t - T) with hX
  have hXc : Continuous X := by fun_prop
  have hlogk : ∀ z : ℝ, k * exp (-(lm * z)) = exp (Real.log k - lm * z) := by
    intro z; rw [exp_sub, exp_log hk0, exp_neg]; field_simp
  have hbar : ∀ t, 0 ≤ t → ∀ x, u t x ≤ exp (Λ * x₀ - Λ * (x - σΛ * t)) := by
    intro t ht x
    have := hx₀ Λ hΛ0 t ht x
    rw [← exp_add] at this
    convert this using 2
    rw [hσΛ]; ring
  have hc₂S : 0 < S - ε₂ - c₂ := by linarith
  have hXlow : ∀ t, T ≤ t → (2 + ε₂) * t < X t := by
    intro t ht
    have h1 := mul_pos (show 0 < c₂ - 2 - ε₂ by linarith) hT0
    have h2 := mul_nonneg (show 0 ≤ σ - 2 - ε₂ by linarith) (show 0 ≤ t - T by linarith)
    simp only [hX]
    linarith
  have hXup : ∀ t, T ≤ t → X t < (S - ε₂) * t := by
    intro t ht
    have h1 := mul_pos hc₂S hT0
    have h2 := mul_nonneg (show 0 ≤ S - ε₂ - σ by linarith) (show 0 ≤ t - T by linarith)
    simp only [hX]
    linarith
  have hΛlm : 0 ≤ Λ - lm := by rw [hΛ]; linarith
  have hcomp := lvClassical_le_deltaWave hd hr ha₀.le hb.le hu₀I hv₀I hsol (δ := δ) (c := c)
    (Y := Y) (ε := ε₁) (T := T) hT0.le hXc hW.1 hW.2.1 hW.2.2.1 hW.2.2.2.1
    (fun ξ => (hbds ξ).1.le) (fun ξ => (hbds ξ).2.2.1.le)
    (fun ξ => by linarith [(hbds ξ).2.2.2]) hε₁0.le haε₁ hεψ
    (fun x hx => by
      have hξ : x - c * T - Y = x - c₂ * T := by rw [hY]; ring
      rw [hξ]
      have hx' : x ≤ c₂ * T := by simpa [hX] using hx
      refine ⟨le_min (hmem T hT0.le x).1.2 ?_, max_le (hmem T hT0.le x).2.1 ?_⟩
      · by_cases h1 : x - c₂ * T ≤ ξst
        · exact (hmem T hT0.le x).1.2.trans (hξst _ h1)
        · push Not at h1
          refine (hbar T hT0.le x).trans (le_trans ?_ (hk _ h1.le))
          rw [hlogk]
          apply exp_le_exp.2
          have hξa : -(x - c₂ * T) ≤ |ξst| := by linarith [neg_abs_le ξst]
          have h3 : (Λ - lm) * (-(x - c₂ * T)) ≤ (Λ - lm) * |ξst| :=
            mul_le_mul_of_nonneg_left hξa hΛlm
          linarith
      · by_cases h1 : x - c₂ * T ≤ ξε
        · linarith [hξε _ h1, (hmem T hT0.le x).2.1]
        · push Not at h1
          have hl : (2 + ε₂) * T < x := by
            have := neg_abs_le ξε
            linarith
          have hr' : x < (S - ε₂) * T := by
            have := mul_pos hc₂S hT0
            linarith
          have hv := hT₁ T hTT₁ x hl hr'
          have := abs_nonneg (u T x)
          have : 1 - 2 * δ ≤ v T x := by
            have := neg_abs_le (v T x - 1); linarith
          linarith [(hbds (x - c₂ * T)).2.2.2])
    (fun t ht => by
      have hs : 0 ≤ t - T := by linarith
      have ht0 : 0 ≤ t := by linarith
      have hξ : X t - c * t - Y = (σ - c) * (t - T) := by rw [hX, hY]; ring
      rw [hξ]
      refine ⟨le_min (hmem t ht0 (X t)).1.2 ?_, max_le (hmem t ht0 (X t)).2.1 ?_⟩
      · by_cases h1 : (σ - c) * (t - T) ≤ ξst
        · exact (hmem t ht0 _).1.2.trans (hξst _ h1)
        · push Not at h1
          refine (hbar t ht0 (X t)).trans (le_trans ?_ (hk _ h1.le))
          rw [hlogk]
          apply exp_le_exp.2
          have hXt : X t - σΛ * t = (c₂ - σΛ) * T + (σ - σΛ) * (t - T) := by rw [hX]; ring
          rw [hXt]
          have h2 := mul_nonneg hs hbr.le
          have h3 : 0 ≤ (Λ - lm) * |ξst| := mul_nonneg hΛlm (abs_nonneg _)
          have e : Λ * ((σ - σΛ) * (t - T)) =
              (t - T) * (Λ * σ - Λ ^ 2 - 1 - lm * (σ - c)) + lm * ((σ - c) * (t - T)) := by
            linear_combination (T - t) * hΛσΛ
          have e2 : Λ * ((c₂ - σΛ) * T + (σ - σΛ) * (t - T)) =
              Λ * (c₂ - σΛ) * T + Λ * ((σ - σΛ) * (t - T)) := by ring
          rw [e2, e]
          linarith
      · have hv := hT₁ t (hTT₁.trans ht) (X t) (hXlow t ht) (hXup t ht)
        have := abs_nonneg (u t (X t))
        have : 1 - 2 * δ ≤ v t (X t) := by
          have := neg_abs_le (v t (X t) - 1); linarith
        linarith [(hbds ((σ - c) * (t - T))).2.2.2])
  -- conclusion
  filter_upwards [eventually_ge_atTop T,
    eventually_ge_atTop ((Ξ + (c₂ - c) * T) / (c₀ - c))] with t ht htΞ x hx1 hx2
  have ht0 : 0 ≤ t := by linarith
  obtain ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩ := hmem t ht0 x
  rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)]
  by_cases hxX : x ≤ X t
  · obtain ⟨h1, h2⟩ := hcomp t ht x hxX
    have hξ : Ξ ≤ x - c * t - Y := by
      rw [div_le_iff₀ (by linarith)] at htΞ
      have := mul_lt_mul_of_pos_right hx1 (show (0 : ℝ) < 1 by norm_num)
      rw [hY]
      linarith
    obtain ⟨hφΞ, hψΞ⟩ := hΞ _ hξ
    have hu' : u t x ≤ η / 4 := h1.trans ((min_le_right _ _).trans hφΞ)
    have hv' : ψ (x - c * t - Y) - ε₁ ≤ v t x := (le_max_right _ _).trans h2
    linarith
  · push Not at hxX
    have hl : (2 + ε₂) * t < x := (hXlow t ht).trans hxX
    have hr' : x < (S - ε₂) * t := by
      have : (S - ε) * t ≤ (S - ε₂) * t := mul_le_mul_of_nonneg_right (by linarith) ht0
      linarith
    have hv := hT₁ t (hTT₁.trans ht) x hl hr'
    rw [abs_of_nonneg hu0, abs_of_nonpos (by linarith)] at hv
    linarith

end GirardinLam.Internal

end
