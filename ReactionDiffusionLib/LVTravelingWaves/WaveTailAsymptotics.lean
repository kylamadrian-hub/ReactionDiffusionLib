/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.TailBoundsV

/-!
# Tail asymptotics of the faster wave

For a wave `IsLVTravelingWave d r a β c U V` with `U' < 0 < V'`, `β > 0`, and
`κe^{−λξ} ≤ U ≤ Ce^{−λξ}` on a right half-line (as for the waves of `FasterWaveExistence`),
`lvWave_tail_asymptotics` gives:

* the roots `−γ < 0 < ρ` of `dρ² + cρ − r`;
* (T1) `U = a₀e^{−λξ} + O(e^{−(λ+ε)ξ})`, `U' = −λa₀e^{−λξ} + O(e^{−(λ+ε)ξ})`, `a₀ > 0`;
* (T2) `kν_* ≤ V' ≤ Kν_*`, `1 − V ≤ Kν_*`, `U ≤ Kν_*` on a right half-line (`nuStar`);
* (T4) on `[0, ∞)`: `U ≍ −U'`, `1 − V ≍ V'`, `U ≤ KV'`, `|U''| ≤ K(−U')`, `|V''| ≤ KV'`.

(T3), the strict monotonicity, is the hypothesis `U' < 0 < V'`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- **A ratio bound on `[0, ∞)`** from an eventual one, for continuous `f` and positive
continuous `g`. -/
theorem exists_le_mul_on_Ici_zero {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hpos : ∀ x, 0 ≤ x → 0 < g x) {X C : ℝ} (hX : ∀ x, X ≤ x → f x ≤ C * g x) :
    ∃ K, 0 ≤ K ∧ ∀ x, 0 ≤ x → f x ≤ K * g x := by
  set X' := max X 0
  have hK : IsCompact (Icc 0 X') := isCompact_Icc
  obtain ⟨m, hm0, hm⟩ : ∃ m, 0 < m ∧ ∀ x ∈ Icc 0 X', m ≤ g x := by
    obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn (nonempty_Icc.2 (le_max_right _ _))
      hg.continuousOn
    exact ⟨g x₀, hpos x₀ hx₀.1, fun x hx => hmin hx⟩
  obtain ⟨Mf, hMf⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  set K := max (max C 0) (|Mf| / m)
  refine ⟨K, le_max_of_le_left (le_max_right _ _), fun x hx => ?_⟩
  rcases le_or_gt X' x with h | h
  · have h1 := hX x ((le_max_left _ _).trans h)
    have hg0 := hpos x hx
    calc f x ≤ C * g x := h1
      _ ≤ K * g x := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
          hg0.le
  · have hxI : x ∈ Icc 0 X' := ⟨hx, h.le⟩
    have hb := hMf x hxI
    rw [Real.norm_eq_abs] at hb
    have h1 : f x ≤ |Mf| := (le_abs_self _).trans (hb.trans (le_abs_self _))
    have h2 := hm x hxI
    have h3 : |Mf| ≤ |Mf| / m * g x := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hm0]
      exact mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    exact h1.trans (h3.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (hpos x hx).le))

private theorem nuStar_pos {lam γ x : ℝ} (hx : 0 ≤ x) : 0 < nuStar lam γ x := by
  unfold nuStar
  split_ifs <;> positivity

/-- **(T2)**, from `lvWave_tail_factor` and the three cases. -/
private theorem tail_T2 {d r a β c lam γ ξ₀ Kz K₀ ε κ C ξs : ℝ} {U V : ℝ → ℝ} (hlam : 0 < lam)
    (hγ : 0 < γ) (hξ₀ : 0 ≤ ξ₀) (hξ₀s : ξs ≤ ξ₀) (hK₀ : 0 < K₀) (hε : 0 < ε)
    (h : IsLVTravelingWave d r a β c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    (hb : ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ)))
    (hZ0 : ∀ x, ξ₀ ≤ x → 0 ≤ -deriv V x + γ * (1 - V x))
    (hZ : ∀ x, ξ₀ ≤ x → -deriv V x + γ * (1 - V x) ≤
      Kz * Real.exp (-(min lam (3 / 2 * min lam γ) * x)))
    (hlead : lam ≤ γ → ∀ x, ξ₀ ≤ x →
      |-deriv V x + γ * (1 - V x) - K₀ * Real.exp (-(lam * x))| ≤
        Kz * Real.exp (-((lam + ε) * x))) :
    ∃ ξ₂ k K, 0 < k ∧ ∀ ξ, ξ₂ ≤ ξ →
      k * nuStar lam γ ξ ≤ deriv V ξ ∧ deriv V ξ ≤ K * nuStar lam γ ξ ∧
      1 - V ξ ≤ K * nuStar lam γ ξ ∧ U ξ ≤ K * nuStar lam γ ξ := by
  obtain ⟨-, -, -, hbV⟩ := lvWave_bounds h hmono
  obtain ⟨hV1, -⟩ := hasDerivAt_of_contDiff_two h.2.1
  have hWd : ∀ x, ξ₀ ≤ x → HasDerivAt (fun x => 1 - V x)
      ((-deriv V x + γ * (1 - V x)) - γ * (1 - V x)) x := fun x _ => by
    have := (hV1 x).const_sub 1
    convert this using 1; ring
  have hUC : ∀ x, ξ₀ ≤ x → U x ≤ C * Real.exp (-(lam * x)) := fun x hx => (hb x (hξ₀s.trans hx)).2
  have hW0 : ∀ x, ξ₀ ≤ x → 0 ≤ 1 - V x := fun x _ => by linarith [(hbV x).2]
  have hV' : ∀ x, γ * (1 - V x) - (-deriv V x + γ * (1 - V x)) = deriv V x := fun x => by ring
  rcases lt_trichotomy lam γ with hl | hl | hl
  · have hρ' : min lam (3 / 2 * min lam γ) = lam := by
      rw [min_eq_left hl.le]; exact min_eq_left (by linarith)
    rw [hρ'] at hZ
    obtain ⟨ξ₂, k, K, -, hk, hbd⟩ := tail_W_of_lt (U := U) hl hlam hK₀ hε hξ₀ hWd hZ0 hZ
      (hlead hl.le) hUC hW0
    refine ⟨ξ₂, k, K, hk, fun x hx => ?_⟩
    simp only [nuStar, hl, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := hbd x hx
    rw [hV'] at h1 h2
    exact ⟨h1, h2, h3, h4⟩
  · subst hl
    have hρ' : min lam (3 / 2 * min lam lam) = lam := by
      rw [min_self]; exact min_eq_left (by linarith)
    rw [hρ'] at hZ
    obtain ⟨ξ₂, k, K, -, hk, hbd⟩ := tail_W_of_eq (U := U) hlam hK₀ hε hξ₀ hWd hZ0 hZ
      (hlead le_rfl) hUC hW0
    refine ⟨ξ₂, k, K, hk, fun x hx => ?_⟩
    simp only [nuStar, lt_irrefl, ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := hbd x hx
    rw [hV'] at h1 h2
    exact ⟨h1, h2, h3, h4⟩
  · have hρ' : γ < min lam (3 / 2 * min lam γ) := by
      rw [min_eq_right hl.le]; exact lt_min hl (by linarith)
    obtain ⟨ξ₂, k, K, -, hk, hbd⟩ := tail_W_of_gt (U := U) hl hγ hρ' hξ₀ hWd hZ0 hZ hUC
      (by linarith [(hbV ξ₀).2])
    refine ⟨ξ₂, k, K, hk, fun x hx => ?_⟩
    simp only [nuStar, not_lt.2 hl.le, (ne_of_gt hl : lam ≠ γ), ↓reduceIte]
    obtain ⟨h1, h2, h3, h4⟩ := hbd x hx
    rw [hV'] at h1 h2
    exact ⟨h1, h2, h3, h4⟩

/-- `|U''| ≤ (|c| + (2 + u⋆)K)(−U')` from `U'' + cU' + U(1 − U − aV) = 0` and `U ≤ K(−U')`. -/
private theorem bound_U2 {a c us KA U0 U1 U2 V0 : ℝ}
    (heq : U2 + c * U1 + U0 * (1 - U0 - a * V0) = 0)
    (hU' : U1 < 0) (hU : 0 < U0) (hus : U0 ≤ us) (hV0 : 0 ≤ V0) (hV1 : V0 ≤ 1) (ha : 0 ≤ a)
    (ha1 : a ≤ 1) (hK : U0 ≤ KA * -U1) : |U2| ≤ (|c| + (2 + us) * KA) * -U1 := by
  have e : U2 = -(c * U1) - U0 * (1 - U0 - a * V0) := by linarith
  have hb1 : |1 - U0 - a * V0| ≤ 2 + us := by
    rw [abs_le]; constructor <;> nlinarith
  have h1 : |U2| ≤ |c| * -U1 + U0 * (2 + us) := by
    rw [e]
    calc |-(c * U1) - U0 * (1 - U0 - a * V0)| ≤ |-(c * U1)| + |U0 * (1 - U0 - a * V0)| :=
          abs_sub _ _
      _ = |c| * -U1 + U0 * |1 - U0 - a * V0| := by
          rw [abs_neg, abs_mul, abs_mul, abs_of_neg hU', abs_of_pos hU]
      _ ≤ |c| * -U1 + U0 * (2 + us) := by gcongr
  have hus0 : 0 ≤ 2 + us := by linarith
  have h2 : U0 * (2 + us) ≤ (2 + us) * KA * -U1 := by
    have := mul_le_mul_of_nonneg_right hK hus0; linarith
  linarith

/-- `|V''| ≤ ((|c| + rK_C + rβK_E)/d)V'` from the `V`-equation, `1 − V ≤ K_CV'` and
`U ≤ K_EV'`. -/
private theorem bound_V2 {d r β c KC KE U0 V0 V1 V2 : ℝ} (hd : 0 < d) (hr : 0 < r) (hβ : 0 < β)
    (heq : d * V2 + c * V1 + r * V0 * (1 - V0 - β * U0) = 0) (hV' : 0 < V1) (hU : 0 < U0)
    (hV0 : 0 ≤ V0) (hV1 : V0 ≤ 1) (hKC : 1 - V0 ≤ KC * V1) (hKE : U0 ≤ KE * V1) :
    |V2| ≤ (|c| + r * KC + r * β * KE) / d * V1 := by
  have e : V2 = (-(c * V1) - r * V0 * (1 - V0 - β * U0)) / d := by
    field_simp; linarith
  have hb1 : |V0 * (1 - V0 - β * U0)| ≤ (1 - V0) + β * U0 := by
    rw [abs_mul, abs_of_nonneg hV0]
    have : |1 - V0 - β * U0| ≤ (1 - V0) + β * U0 := by
      rw [abs_le]; constructor <;> nlinarith [mul_nonneg hβ.le hU.le]
    calc V0 * |1 - V0 - β * U0| ≤ 1 * |1 - V0 - β * U0| :=
          mul_le_mul_of_nonneg_right hV1 (abs_nonneg _)
      _ ≤ _ := by rw [one_mul]; exact this
  have h1 : |V2| ≤ (|c| * V1 + r * ((1 - V0) + β * U0)) / d := by
    rw [e, abs_div, abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    calc |-(c * V1) - r * V0 * (1 - V0 - β * U0)| ≤
          |-(c * V1)| + |r * V0 * (1 - V0 - β * U0)| := abs_sub _ _
      _ = |c| * V1 + r * |V0 * (1 - V0 - β * U0)| := by
          rw [abs_neg, abs_mul, abs_of_pos hV', mul_assoc, abs_mul, abs_of_pos hr]
      _ ≤ |c| * V1 + r * ((1 - V0) + β * U0) := by gcongr
  have h2 : r * ((1 - V0) + β * U0) ≤ (r * KC + r * β * KE) * V1 := by
    have := mul_le_mul_of_nonneg_left hKC hr.le
    have := mul_le_mul_of_nonneg_left hKE (mul_nonneg hr.le hβ.le)
    nlinarith
  have h3 : (|c| * V1 + r * ((1 - V0) + β * U0)) / d ≤ (|c| + r * KC + r * β * KE) / d * V1 := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hd]
    nlinarith
  linarith

/-- **(T4)**, the comparisons on `[0, ∞)`. -/
private theorem tail_T4 {d r a β c lam γ ξ₀ : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 < β) (hlam : 0 < lam)
    (h : IsLVTravelingWave d r a β c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    (hT1 : ∃ a₀ ε K ξ₁, 0 < a₀ ∧ 0 < ε ∧ ∀ ξ, ξ₁ ≤ ξ →
      |U ξ - a₀ * Real.exp (-(lam * ξ))| ≤ K * Real.exp (-((lam + ε) * ξ)) ∧
      |deriv U ξ + lam * a₀ * Real.exp (-(lam * ξ))| ≤ K * Real.exp (-((lam + ε) * ξ)))
    {ξ₂ k K₂ : ℝ} (hk : 0 < k) (hT2 : ∀ ξ, ξ₂ ≤ ξ →
      k * nuStar lam γ ξ ≤ deriv V ξ ∧ deriv V ξ ≤ K₂ * nuStar lam γ ξ ∧
      1 - V ξ ≤ K₂ * nuStar lam γ ξ ∧ U ξ ≤ K₂ * nuStar lam γ ξ)
    (hVW : ∀ x, ξ₀ ≤ x → deriv V x ≤ γ * (1 - V x)) :
    ∃ K, 0 ≤ K ∧ ∀ ξ, 0 ≤ ξ →
      U ξ ≤ K * -deriv U ξ ∧ -deriv U ξ ≤ K * U ξ ∧
      1 - V ξ ≤ K * deriv V ξ ∧ deriv V ξ ≤ K * (1 - V ξ) ∧ U ξ ≤ K * deriv V ξ ∧
      |deriv (deriv U) ξ| ≤ K * -deriv U ξ ∧ |deriv (deriv V) ξ| ≤ K * deriv V ξ := by
  obtain ⟨a₀, ε₁, KU, ξ₁, ha₀, hε₁, hUa⟩ := hT1
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds h hmono
  have hvs := lvVStar_nonneg (b := β) ha0 ha1
  have cU := h.1.continuous
  have cV := h.2.1.continuous
  have cU' := h.1.continuous_deriv (by norm_num)
  have cV' := h.2.1.continuous_deriv (by norm_num)
  -- eventual bounds for `U` and `−U'`
  set kk := min (a₀ / 2) (lam * a₀ / 2) with hkk
  have hkk0 : 0 < kk := lt_min (half_pos ha₀) (by positivity)
  obtain ⟨x₄, hx₄, hsm⟩ := eventually_small (K := |KU|) (ξ₀ := ξ₁) hε₁ hkk0
  have hUev : ∀ x, x₄ ≤ x → (a₀ / 2) * Real.exp (-(lam * x)) ≤ U x ∧
      U x ≤ (3 * a₀ / 2) * Real.exp (-(lam * x)) ∧
      (lam * a₀ / 2) * Real.exp (-(lam * x)) ≤ -deriv U x ∧
      -deriv U x ≤ (3 * lam * a₀ / 2) * Real.exp (-(lam * x)) := fun x hx => by
    obtain ⟨h1, h2⟩ := hUa x (hx₄.trans hx)
    have hE := Real.exp_pos (-(lam * x))
    have hs : |KU| * Real.exp (-((lam + ε₁) * x)) ≤ kk * Real.exp (-(lam * x)) := by
      rw [← expNeg_mul_expNeg]
      calc |KU| * (Real.exp (-(lam * x)) * Real.exp (-(ε₁ * x))) =
            Real.exp (-(lam * x)) * (|KU| * Real.exp (-(ε₁ * x))) := by ring
        _ ≤ Real.exp (-(lam * x)) * kk := mul_le_mul_of_nonneg_left (hsm x hx) hE.le
        _ = kk * Real.exp (-(lam * x)) := by ring
    have h1' := h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self KU)
      (Real.exp_pos _).le).trans hs)
    have h2' := h2.trans ((mul_le_mul_of_nonneg_right (le_abs_self KU)
      (Real.exp_pos _).le).trans hs)
    have hk1 : kk ≤ a₀ / 2 := min_le_left _ _
    have hk2 : kk ≤ lam * a₀ / 2 := min_le_right _ _
    rw [abs_le] at h1' h2'
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  obtain ⟨KA, hKA0, hKA⟩ := exists_le_mul_on_Ici_zero (f := U) (g := fun x => -deriv U x) cU cU'.neg
    (fun x _ => by linarith [(hmono x).1]) (X := x₄) (C := 3 / lam) (fun x hx => by
      obtain ⟨-, h2, h3, -⟩ := hUev x hx
      have : 3 / lam * (lam * a₀ / 2 * Real.exp (-(lam * x))) =
          3 * a₀ / 2 * Real.exp (-(lam * x)) := by field_simp
      nlinarith [div_pos (by norm_num : (0 : ℝ) < 3) hlam])
  obtain ⟨KB, hKB0, hKB⟩ := exists_le_mul_on_Ici_zero (f := fun x => -deriv U x) (g := U) cU'.neg cU
    (fun x _ => (hbU x).1) (X := x₄) (C := 3 * lam) (fun x hx => by
      obtain ⟨h1, -, -, h4⟩ := hUev x hx
      nlinarith)
  -- `W ≍ V'` and `U ≲ V'`
  have hev : ∀ x, max ξ₂ 0 ≤ x → 1 - V x ≤ K₂ / k * deriv V x ∧ U x ≤ K₂ / k * deriv V x :=
    fun x hx => by
      obtain ⟨h1, -, h3, h4⟩ := hT2 x ((le_max_left _ _).trans hx)
      have hpos := nuStar_pos (lam := lam) (γ := γ) ((le_max_right _ _).trans hx)
      have hK₂ : 0 ≤ K₂ := by
        by_contra hn; push Not at hn
        have := mul_neg_of_neg_of_pos hn hpos; linarith [(hbU x).1]
      have e : K₂ * nuStar lam γ x = K₂ / k * (k * nuStar lam γ x) := by field_simp
      have h5 := mul_le_mul_of_nonneg_left h1 (div_nonneg hK₂ hk.le)
      constructor <;> linarith
  obtain ⟨KC, hKC0, hKC⟩ := exists_le_mul_on_Ici_zero (f := fun x => 1 - V x) (g := deriv V)
    (continuous_const.sub cV) cV' (fun x _ => (hmono x).2) (fun x hx => (hev x hx).1)
  obtain ⟨KD, hKD0, hKD⟩ := exists_le_mul_on_Ici_zero (f := deriv V) (g := fun x => 1 - V x) cV'
    (continuous_const.sub cV) (fun x _ => by linarith [(hbV x).2]) (X := ξ₀) (C := γ) hVW
  obtain ⟨KE, hKE0, hKE⟩ := exists_le_mul_on_Ici_zero (f := U) (g := deriv V) cU cV'
    (fun x _ => (hmono x).2) (fun x hx => (hev x hx).2)
  -- the second derivatives
  set us := lvUStar a β
  have hus0 : 0 ≤ us := (hbU 0).1.le.trans (hbU 0).2.le
  set KU2 := |c| + (2 + us) * KA
  set KV2 := (|c| + r * KC + r * β * KE) / d
  set K := max KA (max KB (max KC (max KD (max KE (max KU2 KV2)))))
  have k1 : KA ≤ K := le_max_left _ _
  have k2 : KB ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k3 : KC ≤ K := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k4 : KD ≤ K := (((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)
  have k5 : KE ≤ K := ((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)
  have k6 : KU2 ≤ K := (((((le_max_left _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  have k7 : KV2 ≤ K := (((((le_max_right _ _).trans (le_max_right _ _)).trans
    (le_max_right _ _)).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
    (le_max_right _ _)
  refine ⟨K, hKA0.trans k1, fun x hx => ?_⟩
  have hU' := (hmono x).1
  have hV' := (hmono x).2
  have hUx := (hbU x).1
  have hV0 : 0 ≤ V x := hvs.trans (hbV x).1.le
  have hKA' := hKA x hx
  have hKC' := hKC x hx
  have hKE' := hKE x hx
  refine ⟨hKA'.trans (mul_le_mul_of_nonneg_right k1 (by linarith)),
    (hKB x hx).trans (mul_le_mul_of_nonneg_right k2 hUx.le),
    hKC'.trans (mul_le_mul_of_nonneg_right k3 hV'.le),
    (hKD x hx).trans (mul_le_mul_of_nonneg_right k4 (by linarith [(hbV x).2])),
    hKE'.trans (mul_le_mul_of_nonneg_right k5 hV'.le), ?_, ?_⟩
  · exact (bound_U2 (h.2.2.1 x) hU' hUx (hbU x).2.le hV0 (hbV x).2.le ha0 ha1.le hKA').trans
      (mul_le_mul_of_nonneg_right k6 (by linarith))
  · exact (bound_V2 hd hr hβ (h.2.2.2.1 x) hV' hUx hV0 (hbV x).2.le hKC' hKE').trans
      (mul_le_mul_of_nonneg_right k7 hV'.le)

/-- **Tail asymptotics of the faster wave.** -/
theorem lvWave_tail_asymptotics {d r a β c lam Lam : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hr : 0 < r)
    (ha0 : 0 ≤ a) (ha1 : a < 1) (hβ : 0 < β) (hsum : lam + Lam = c)
    (hprod : lam * Lam = 1 - a) (hlam : 0 < lam) (hLam : lam < Lam)
    (h : IsLVTravelingWave d r a β c U V) (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ)
    {κ C ξs : ℝ} (hκ : 0 < κ)
    (hb : ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ))) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧ d * (γ - ρ) = c ∧ d * γ * ρ = r ∧
      (∃ a₀ ε K ξ₁, 0 < a₀ ∧ 0 < ε ∧ ∀ ξ, ξ₁ ≤ ξ →
        |U ξ - a₀ * Real.exp (-(lam * ξ))| ≤ K * Real.exp (-((lam + ε) * ξ)) ∧
        |deriv U ξ + lam * a₀ * Real.exp (-(lam * ξ))| ≤ K * Real.exp (-((lam + ε) * ξ))) ∧
      (∃ ξ₂ k K, 0 < k ∧ ∀ ξ, ξ₂ ≤ ξ →
        k * nuStar lam γ ξ ≤ deriv V ξ ∧ deriv V ξ ≤ K * nuStar lam γ ξ ∧
        1 - V ξ ≤ K * nuStar lam γ ξ ∧ U ξ ≤ K * nuStar lam γ ξ) ∧
      (∃ K, 0 ≤ K ∧ ∀ ξ, 0 ≤ ξ →
        U ξ ≤ K * -deriv U ξ ∧ -deriv U ξ ≤ K * U ξ ∧
        1 - V ξ ≤ K * deriv V ξ ∧ deriv V ξ ≤ K * (1 - V ξ) ∧ U ξ ≤ K * deriv V ξ ∧
        |deriv (deriv U) ξ| ≤ K * -deriv U ξ ∧ |deriv (deriv V) ξ| ≤ K * deriv V ξ) := by
  obtain ⟨γ, ρ, ξ₀, M, Kz, K₀, ε, hγ, hρ, hcγ, hrγ, hξ₀, hξ₀s, hε, hK₀, hZ0, hZ, -, hlead⟩ :=
    lvWave_tail_factor hd hr ha0 ha1 hβ hsum hprod hlam hLam h hmono hκ hb
  have hT1 := lvWave_tail_U hd hr ha0 ha1 hβ.le hsum hprod hlam hLam h hmono hκ hb
  obtain ⟨hT2ξ, hT2k, hT2K, hT2k0, hT2⟩ := tail_T2 hlam hγ hξ₀ hξ₀s hK₀ hε h hmono hb hZ0 hZ hlead
  refine ⟨γ, ρ, hγ, hρ, hcγ, hrγ, hT1, ⟨hT2ξ, hT2k, hT2K, hT2k0, hT2⟩, ?_⟩
  exact tail_T4 hd hr ha0 ha1 hβ hlam h hmono hT1 hT2k0 hT2
    (fun x hx => by have := hZ0 x hx; linarith)

end ReactionDiffusionLib.LV

end
