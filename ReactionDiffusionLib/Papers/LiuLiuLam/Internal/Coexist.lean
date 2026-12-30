/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.LiuLiuLam.Internal.Thm12Back

/-!
# Convergence to the coexistence state on cones (two species, weak competition)

Tool for Q. Liu, S. Liu, K.-Y. Lam I and II (the coexistence zones of I Theorems 1.3, 1.4 and
II Theorems 1.3, 1.5; I Lemma 2.3). For a
classical solution of `u_t − u_xx = u(1 − u − av)`, `v_t − dv_xx = rv(1 − v − bu)` with data in
`[0, 1]`, `0 < a, b < 1`: if `u, v ≥ m₀ > 0` eventually on every cone strictly inside
`α₀t ≤ x ≤ β₀t`, then `(u, v) → (k₁, k₂) = ((1 − a)/(1 − ab), (1 − b)/(1 − ab))` there
(`tendsto_coexist_of_good`). Route (no limits of translates, no Liouville theorem): the box
iteration of `ThmBIter`; with `D` the largest deviation of the four bounds from `(k₁, k₂)`,
one step maps `D` to `max(a, b)·D` (`k₁ = 1 − ak₂`, `k₂ = 1 − bk₁`).
-/

public section

namespace LiuLiuLam.Internal.ThmB

open Set Filter Topology Real ReactionDiffusionLib ReactionDiffusionLib.Competition
  ReactionDiffusionLib.Comparison GirardinLam.Internal

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- The four bounds `mu ≤ u ≤ Mu`, `mv ≤ v ≤ Mv`, eventually on every smaller cone. -/
@[expose] def Good4 (u v : ℝ → ℝ → ℝ) (mu Mu mv Mv α₀ β₀ : ℝ) : Prop :=
  GoodLower u mu α₀ β₀ ∧ GoodUpper1 u Mu α₀ β₀ ∧ GoodLower v mv α₀ β₀ ∧ GoodUpper1 v Mv α₀ β₀

theorem goodUpper1_mono {w : ℝ → ℝ → ℝ} {M M' α₀ β₀ : ℝ} (h : GoodUpper1 w M α₀ β₀)
    (hM : M ≤ M') : GoodUpper1 w M' α₀ β₀ := fun α β hα hβ => by
  obtain ⟨T, hT⟩ := h α β hα hβ
  exact ⟨T, fun t ht x h1 h2 => (hT t ht x h1 h2).trans hM⟩

/-- **One step of the coexistence iteration.** -/
theorem good4_step (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (hb₀ : 0 < b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {m₀ mu Mu mv Mv α₀ β₀ ε : ℝ}
    (hm₀ : 0 < m₀) (hε : 0 < ε) (hgu : GoodLower u m₀ α₀ β₀) (hgv : GoodLower v m₀ α₀ β₀)
    (h : Good4 u v mu Mu mv Mv α₀ β₀) :
    Good4 u v (1 - a * Mv - ε) (max (1 - a * mv) 0 + ε) (1 - b * Mu - ε)
      (max (1 - b * mu) 0 + ε) α₀ β₀ := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hu₀I hv₀I hsol
  obtain ⟨hU, hV, hUeq, hVeq⟩ := lvClassical_hasC21 hsol
  obtain ⟨hlu, huu, hlv, huv⟩ := h
  have hmu : ∀ t, 0 ≤ t → ∀ x, 0 ≤ u t x ∧ u t x ≤ 1 := fun t ht x => (hmem t ht x).1
  have hmv : ∀ t, 0 ≤ t → ∀ x, 0 ≤ v t x ∧ v t x ≤ 1 := fun t ht x => (hmem t ht x).2
  have hzero : GoodUpper1 (fun _ _ => (0 : ℝ)) 0 α₀ β₀ := fun _ _ _ _ =>
    ⟨0, fun _ _ _ _ _ => le_rfl⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- lower bound for `u`
    have := lower_of_good2 (D := 1) (ρ := 1) (a₁ := a) (a₂ := 0) (M₁ := Mv) (M₂ := 0)
      (m₀ := m₀) (ε := ε) one_pos one_pos ha₀.le le_rfl hm₀ hε (w := u) (v₁ := v)
      (v₂ := fun _ _ => 0) hU hsol.1 hmu (fun p hp => le_of_eq (by
        rw [hUeq p hp]; ring)) hgu huv hzero
    exact this.mono (by linarith)
  · -- upper bound for `u`
    exact upper_of_good (D := 1) (ρ := 1) (a := a) one_pos one_pos ha₀.le hε hU hsol.1 hmu
      (fun p hp => le_of_eq (by rw [hUeq p hp]; ring)) hlv
  · -- lower bound for `v`
    have := lower_of_good2 (D := d) (ρ := r) (a₁ := b) (a₂ := 0) (M₁ := Mu) (M₂ := 0)
      (m₀ := m₀) (ε := ε) hd hr hb₀.le le_rfl hm₀ hε (w := v) (v₁ := u)
      (v₂ := fun _ _ => 0) hV hsol.2.1 hmv (fun p hp => le_of_eq (by
        rw [hVeq p hp]; ring)) hgv huu hzero
    exact this.mono (by linarith)
  · -- upper bound for `v`
    exact upper_of_good (D := d) (ρ := r) (a := b) hd hr hb₀.le hε hV hsol.2.1 hmv
      (fun p hp => le_of_eq (by rw [hVeq p hp]; ring)) hlu

/-- **Convergence to the coexistence state** on cones where `u, v ≥ m₀ > 0`. -/
theorem tendsto_coexist_of_good (hd : 0 < d) (hr : 0 < r) (ha₀ : 0 < a) (ha₁ : a < 1)
    (hb₀ : 0 < b) (hb₁ : b < 1)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {m₀ α₀ β₀ : ℝ} (hm₀ : 0 < m₀)
    (hgu : GoodLower u m₀ α₀ β₀) (hgv : GoodLower v m₀ α₀ β₀) :
    ∀ α β, α₀ < α → β < β₀ → ∀ η > (0 : ℝ), ∃ T : ℝ, ∀ t, T ≤ t → ∀ x, α * t ≤ x →
      x ≤ β * t → |u t x - (1 - a) / (1 - a * b)| + |v t x - (1 - b) / (1 - a * b)| ≤ η := by
  have hmem := lvClassical_mem_Icc hd hr ha₀.le hb₀.le hu₀I hv₀I hsol
  set k₁ := (1 - a) / (1 - a * b) with hk₁
  set k₂ := (1 - b) / (1 - a * b) with hk₂
  have hab : 0 < 1 - a * b := by nlinarith
  have habne : 1 - a * b ≠ 0 := hab.ne'
  have hk₁e : 1 - a * k₂ = k₁ := by rw [hk₁, hk₂]; field_simp; ring
  have habne' : 1 - b * a ≠ 0 := by rw [mul_comm]; exact habne
  have hk₂e : 1 - b * k₁ = k₂ := by rw [hk₁, hk₂]; field_simp; ring
  have hk₁0 : 0 ≤ k₁ := div_nonneg (by linarith) hab.le
  have hk₂0 : 0 ≤ k₂ := div_nonneg (by linarith) hab.le
  have hk₁1 : k₁ ≤ 1 := by rw [hk₁, div_le_one hab]; nlinarith
  have hk₂1 : k₂ ≤ 1 := by rw [hk₂, div_le_one hab]; nlinarith
  set θ := max a b with hθ
  have hθ0 : 0 ≤ θ := le_max_of_le_left ha₀.le
  have hθ1 : θ < 1 := max_lt ha₁ hb₁
  have hzu : GoodLower u 0 α₀ β₀ := goodLower_zero (fun t ht x => (hmem t ht x).1.1) α₀ β₀
  have hzv : GoodLower v 0 α₀ β₀ := goodLower_zero (fun t ht x => (hmem t ht x).2.1) α₀ β₀
  have h1u : GoodUpper1 u 1 α₀ β₀ := fun _ _ _ _ => ⟨0, fun t ht x _ _ => (hmem t ht x).1.2⟩
  have h1v : GoodUpper1 v 1 α₀ β₀ := fun _ _ _ _ => ⟨0, fun t ht x _ _ => (hmem t ht x).2.2⟩
  have hind : ∀ n : ℕ, ∀ ε > (0 : ℝ), Good4 u v (k₁ - θ ^ n - ε) (k₁ + θ ^ n + ε)
      (k₂ - θ ^ n - ε) (k₂ + θ ^ n + ε) α₀ β₀ := by
    intro n
    induction n with
    | zero =>
      intro ε hε
      simp only [pow_zero]
      exact ⟨hzu.mono (by linarith), goodUpper1_mono h1u (by linarith),
        hzv.mono (by linarith), goodUpper1_mono h1v (by linarith)⟩
    | succ n ih =>
      intro ε hε
      have hD : 0 ≤ θ ^ n := pow_nonneg hθ0 n
      have h := good4_step hd hr ha₀ hb₀ hu₀I hv₀I hsol hm₀ (by positivity : (0 : ℝ) < ε / 2)
        hgu hgv (ih (ε / 2) (by positivity))
      obtain ⟨hlu, huu, hlv, huv⟩ := h
      set D := θ ^ n + ε / 2 with hDdef
      have haθ : a ≤ θ := le_max_left _ _
      have hbθ : b ≤ θ := le_max_right _ _
      have hθD : θ * D ≤ θ ^ (n + 1) + ε / 2 := by
        rw [hDdef, pow_succ]
        have : θ * (ε / 2) ≤ ε / 2 := by nlinarith
        nlinarith
      have haD : a * D ≤ θ * D := mul_le_mul_of_nonneg_right haθ (by positivity)
      have hbD : b * D ≤ θ * D := mul_le_mul_of_nonneg_right hbθ (by positivity)
      refine ⟨hlu.mono ?_, goodUpper1_mono huu ?_, hlv.mono ?_, goodUpper1_mono huv ?_⟩
      · have e : 1 - a * (k₂ + θ ^ n + ε / 2) = k₁ - a * D := by rw [hDdef, ← hk₁e]; ring
        rw [e]; linarith
      · have e : 1 - a * (k₂ - θ ^ n - ε / 2) = k₁ + a * D := by rw [hDdef, ← hk₁e]; ring
        rw [e, max_eq_left (by nlinarith)]; linarith
      · have e : 1 - b * (k₁ + θ ^ n + ε / 2) = k₂ - b * D := by rw [hDdef, ← hk₂e]; ring
        rw [e]; linarith
      · have e : 1 - b * (k₁ - θ ^ n - ε / 2) = k₂ + b * D := by rw [hDdef, ← hk₂e]; ring
        rw [e, max_eq_left (by nlinarith)]; linarith
  intro α β hα hβ η hη
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < η / 4 by positivity) hθ1
  obtain ⟨hlu, huu, hlv, huv⟩ := hind n (η / 8) (by positivity)
  obtain ⟨T₁, hT₁⟩ := hlu α β hα hβ
  obtain ⟨T₂, hT₂⟩ := huu α β hα hβ
  obtain ⟨T₃, hT₃⟩ := hlv α β hα hβ
  obtain ⟨T₄, hT₄⟩ := huv α β hα hβ
  refine ⟨max (max T₁ T₂) (max T₃ T₄), fun t ht x h1 h2 => ?_⟩
  have a1 := hT₁ t ((le_max_left _ _).trans ((le_max_left _ _).trans ht)) x h1 h2
  have a2 := hT₂ t ((le_max_right _ _).trans ((le_max_left _ _).trans ht)) x h1 h2
  have a3 := hT₃ t ((le_max_left _ _).trans ((le_max_right _ _).trans ht)) x h1 h2
  have a4 := hT₄ t ((le_max_right _ _).trans ((le_max_right _ _).trans ht)) x h1 h2
  have e1 : |u t x - k₁| ≤ θ ^ n + η / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  have e2 : |v t x - k₂| ≤ θ ^ n + η / 8 := abs_le.2 ⟨by linarith, by linarith⟩
  linarith

end LiuLiuLam.Internal.ThmB

end
