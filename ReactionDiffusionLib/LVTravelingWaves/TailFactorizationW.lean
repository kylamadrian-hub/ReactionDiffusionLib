/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.TailRateBootstrapW
public import ReactionDiffusionLib.LVTravelingWaves.TailAsympU
public import ReactionDiffusionLib.LVTravelingWaves.FasterWaveAssemblyLemmas

/-!
# Tail asymptotics of the faster wave: the factor `Z = W' + γW`

For a wave with `W = 1 − V`, the `W`-equation is `dW'' + cW' − rW = g` with
`g = −rβUV − rW² ≤ 0`. With `−γ < 0 < ρ` the roots of `dρ² + cρ − r` it factors as
`d(∂ − ρ)(∂ + γ)W = g`: the function `Z = W' + γW` solves `Z' = ρZ + g/d` (`lvW_Zeq`).

`lvWave_tail_factor` collects what the three cases `λ < γ`, `λ = γ`, `λ > γ` of `TailBoundsV` need:
* `0 ≤ Z ≤ K_Z e^{−ρ'ξ}` with `ρ' = min(λ, (3/2)min(λ, γ))`;
* `W ≤ Me^{−(3/4)min(λ, γ)ξ}` (the bootstrap);
* if `λ ≤ γ`: `|Z − K₀e^{−λξ}| ≤ K_Z e^{−(λ+ε)ξ}` with `K₀ = rβa₀/(d(ρ + λ)) > 0`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set Filter Topology

/-- The roots `−γ < 0 < ρ` of `dρ² + cρ − r`: `d(γ − ρ) = c`, `dγρ = r`. -/
theorem exists_W_roots {d r : ℝ} (hd : 0 < d) (hr : 0 < r) (c : ℝ) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧ d * (γ - ρ) = c ∧ d * γ * ρ = r := by
  obtain ⟨ρm, ρp, hm, hp, h1, h2⟩ := exists_char_roots hd hr c
  have hne : ρm - ρp ≠ 0 := by linarith
  have hc : c = -(d * (ρm + ρp)) := by
    have : (ρm - ρp) * (d * (ρm + ρp) + c) = 0 := by linear_combination h1 - h2
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hne
    · linarith
  refine ⟨-ρm, ρp, by linarith, hp, by rw [hc]; ring, ?_⟩
  have : r = d * ρp ^ 2 + c * ρp := by linarith
  rw [this, hc]; ring

/-- **The factor equation** `Z' = ρZ + g/d`. -/
private theorem lvW_Zeq {d r a β c γ ρ : ℝ} {U V : ℝ → ℝ} (hd : 0 < d) (hc : d * (γ - ρ) = c)
    (hr : d * γ * ρ = r) (h : IsLVTravelingWave d r a β c U V) (x : ℝ) :
    -deriv (deriv V) x + γ * -deriv V x =
      ρ * (-deriv V x + γ * (1 - V x)) +
        (-(r * β * U x * V x) - r * (1 - V x) ^ 2) / d := by
  have he := h.2.2.2.1 x
  have key : d * (-deriv (deriv V) x + γ * -deriv V x) =
      d * (ρ * (-deriv V x + γ * (1 - V x))) + (-(r * β * U x * V x) - r * (1 - V x) ^ 2) := by
    linear_combination (-1) * he - (deriv V x) * hc - (1 - V x) * hr
  field_simp
  linear_combination key

/-- **The leading term of `Z`.** If `Z' = ρZ + g/d` with `Z` bounded and
`g = −rβU + rβUW − rW²`, where `U = a₀e^{−λx} + O(e^{−(λ+ε₁)x})`, `0 ≤ U ≤ Ce^{−λx}` and
`0 ≤ W ≤ Me^{−(3/4)λx}`, then `Z = K₀e^{−λx} + O(e^{−(λ+ε)x})` with `K₀ = rβa₀/(d(ρ + λ))` and
`ε = min(ε₁, λ/2)`. -/
private theorem lead_term {Z Z' g U W : ℝ → ℝ} {ρ d lam r β a₀ KU ε₁ C M Bz ξ₀ : ℝ} (hρ : 0 < ρ)
    (hd : 0 < d) (hlam : 0 < lam) (hr : 0 ≤ r) (hβ : 0 ≤ β) (hε₁ : 0 < ε₁) (hC0 : 0 ≤ C)
    (hM0 : 0 ≤ M) (hZd : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x)
    (hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + g x / d) (hZB : ∀ x, ξ₀ ≤ x → |Z x| ≤ Bz)
    (hg : ∀ x, ξ₀ ≤ x → g x = -(r * β * U x * (1 - W x)) - r * W x ^ 2)
    (hUa : ∀ x, ξ₀ ≤ x → |U x - a₀ * Real.exp (-(lam * x))| ≤
      KU * Real.exp (-((lam + ε₁) * x)))
    (hU : ∀ x, ξ₀ ≤ x → 0 ≤ U x ∧ U x ≤ C * Real.exp (-(lam * x)))
    (hW : ∀ x, ξ₀ ≤ x → 0 ≤ W x ∧ W x ≤ M * Real.exp (-(3 / 4 * lam * x))) (hξ₀ : 0 ≤ ξ₀) :
    ∃ Kz, ∀ x, ξ₀ ≤ x →
      |Z x - r * β * a₀ / (d * (ρ + lam)) * Real.exp (-(lam * x))| ≤
        Kz * Real.exp (-((lam + min ε₁ (lam / 2)) * x)) := by
  set ε := min ε₁ (lam / 2) with hε
  have hε0 : 0 < ε := lt_min hε₁ (half_pos hlam)
  set K₀ := r * β * a₀ / (d * (ρ + lam)) with hK₀
  have hρl : 0 < ρ + lam := by linarith
  set HE := r * β * |KU| + r * β * C * M + r * M ^ 2 with hHE
  set E : ℝ → ℝ := fun x => g x + r * β * a₀ * Real.exp (-(lam * x)) with hE
  have hEb : ∀ x, ξ₀ ≤ x → |E x / d| ≤ HE / d * Real.exp (-((lam + ε) * x)) := by
    intro x hx
    have hx0 : 0 ≤ x := hξ₀.trans hx
    have hEe : E x = -(r * β) * (U x - a₀ * Real.exp (-(lam * x))) +
        r * β * (U x * W x) - r * W x ^ 2 := by simp only [hE]; rw [hg x hx]; ring
    obtain ⟨hU0, hUx⟩ := hU x hx
    obtain ⟨hW0, hWx⟩ := hW x hx
    have e1 : Real.exp (-((lam + ε₁) * x)) ≤ Real.exp (-((lam + ε) * x)) :=
      expNeg_le_expNeg (by linarith [min_le_left ε₁ (lam / 2)]) hx0
    have e2 : Real.exp (-(lam * x)) * Real.exp (-(3 / 4 * lam * x)) ≤
        Real.exp (-((lam + ε) * x)) := by
      rw [expNeg_mul_expNeg]
      exact expNeg_le_expNeg (by linarith [min_le_right ε₁ (lam / 2)]) hx0
    have e3 : Real.exp (-(3 / 4 * lam * x)) ^ 2 ≤ Real.exp (-((lam + ε) * x)) := by
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.2 (by push_cast; nlinarith [min_le_right ε₁ (lam / 2)])
    have hKU : |U x - a₀ * Real.exp (-(lam * x))| ≤ |KU| * Real.exp (-((lam + ε) * x)) :=
      (hUa x hx).trans (mul_le_mul (le_abs_self _) e1 (Real.exp_pos _).le (abs_nonneg _))
    have hUW : U x * W x ≤ C * M * Real.exp (-((lam + ε) * x)) := by
      have := mul_le_mul hUx hWx hW0 (by positivity)
      calc U x * W x ≤ C * Real.exp (-(lam * x)) * (M * Real.exp (-(3 / 4 * lam * x))) := this
        _ = C * M * (Real.exp (-(lam * x)) * Real.exp (-(3 / 4 * lam * x))) := by ring
        _ ≤ C * M * Real.exp (-((lam + ε) * x)) :=
            mul_le_mul_of_nonneg_left e2 (mul_nonneg hC0 hM0)
    have hW2 : W x ^ 2 ≤ M ^ 2 * Real.exp (-((lam + ε) * x)) := by
      calc W x ^ 2 ≤ (M * Real.exp (-(3 / 4 * lam * x))) ^ 2 := pow_le_pow_left₀ hW0 hWx 2
        _ = M ^ 2 * Real.exp (-(3 / 4 * lam * x)) ^ 2 := by ring
        _ ≤ M ^ 2 * Real.exp (-((lam + ε) * x)) := mul_le_mul_of_nonneg_left e3 (sq_nonneg M)
    have hrb : 0 ≤ r * β := mul_nonneg hr hβ
    have hUW0 := mul_nonneg hU0 hW0
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd, hEe]
    have tri : |-(r * β) * (U x - a₀ * Real.exp (-(lam * x))) + r * β * (U x * W x) -
        r * W x ^ 2| ≤ r * β * |U x - a₀ * Real.exp (-(lam * x))| + r * β * (U x * W x) +
          r * W x ^ 2 := by
      have h1 := abs_sub (-(r * β) * (U x - a₀ * Real.exp (-(lam * x))) + r * β * (U x * W x))
        (r * W x ^ 2)
      have h2 := abs_add_le (-(r * β) * (U x - a₀ * Real.exp (-(lam * x)))) (r * β * (U x * W x))
      rw [abs_mul, abs_neg, abs_of_nonneg hrb, abs_of_nonneg (mul_nonneg hrb hUW0)] at h2
      rw [abs_of_nonneg (mul_nonneg hr (sq_nonneg _))] at h1
      linarith
    calc _ ≤ r * β * |U x - a₀ * Real.exp (-(lam * x))| + r * β * (U x * W x) +
          r * W x ^ 2 := tri
      _ ≤ r * β * (|KU| * Real.exp (-((lam + ε) * x))) +
            r * β * (C * M * Real.exp (-((lam + ε) * x))) +
            r * (M ^ 2 * Real.exp (-((lam + ε) * x))) := by gcongr
      _ = HE / d * Real.exp (-((lam + ε) * x)) * d := by simp only [hHE]; field_simp
  have hZt : ∀ x, ξ₀ ≤ x → HasDerivAt (fun x => Z x - K₀ * Real.exp (-(lam * x)))
      (Z' x - K₀ * (-lam * Real.exp (-(lam * x)))) x := fun x hx =>
    (hZd x hx).sub ((hasDerivAt_expNeg lam x).const_mul K₀)
  have hZte : ∀ x, ξ₀ ≤ x → Z' x - K₀ * (-lam * Real.exp (-(lam * x))) =
      ρ * (Z x - K₀ * Real.exp (-(lam * x))) + E x / d := fun x hx => by
    rw [hZe x hx]
    have : K₀ * (ρ + lam) = r * β * a₀ / d := by rw [hK₀]; field_simp
    simp only [hE]
    linear_combination (Real.exp (-(lam * x))) * this
  have hK0 : 0 ≤ |K₀| := abs_nonneg _
  have hZtB : ∀ x, ξ₀ ≤ x → |Z x - K₀ * Real.exp (-(lam * x))| ≤ Bz + |K₀| := fun x hx => by
    have h1 := hZB x hx
    have h2 : |K₀ * Real.exp (-(lam * x))| ≤ |K₀| := by
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right hK0 (expNeg_le_one hlam.le (hξ₀.trans hx))
    calc |Z x - K₀ * Real.exp (-(lam * x))| ≤ |Z x| + |K₀ * Real.exp (-(lam * x))| :=
          abs_sub _ _
      _ ≤ Bz + |K₀| := add_le_add h1 h2
  exact ⟨HE / d / (ρ + (lam + ε)), backward_decay hρ (by linarith) hZt hZte hEb hZtB⟩

/-- **The factor `Z = W' + γW`.** -/
theorem lvWave_tail_factor {d r a β c lam Lam : ℝ} {U V : ℝ → ℝ} (hd : 0 < d)
    (hr : 0 < r) (ha0 : 0 ≤ a)
    (ha1 : a < 1) (hβ : 0 < β) (hsum : lam + Lam = c) (hprod : lam * Lam = 1 - a)
    (hlam : 0 < lam) (hLam : lam < Lam) (h : IsLVTravelingWave d r a β c U V)
    (hmono : ∀ ξ, deriv U ξ < 0 ∧ 0 < deriv V ξ) {κ C ξs : ℝ} (hκ : 0 < κ)
    (hb : ∀ ξ, ξs ≤ ξ → κ * Real.exp (-(lam * ξ)) ≤ U ξ ∧ U ξ ≤ C * Real.exp (-(lam * ξ))) :
    ∃ γ ρ ξ₀ M Kz K₀ ε : ℝ, 0 < γ ∧ 0 < ρ ∧ d * (γ - ρ) = c ∧ d * γ * ρ = r ∧ 0 ≤ ξ₀ ∧
      ξs ≤ ξ₀ ∧ 0 < ε ∧ 0 < K₀ ∧
      (∀ x, ξ₀ ≤ x → 0 ≤ -deriv V x + γ * (1 - V x)) ∧
      (∀ x, ξ₀ ≤ x → -deriv V x + γ * (1 - V x) ≤
        Kz * Real.exp (-(min lam (3 / 2 * min lam γ) * x))) ∧
      (∀ x, ξ₀ ≤ x → 1 - V x ≤ M * Real.exp (-(3 / 4 * min lam γ * x))) ∧
      (lam ≤ γ → ∀ x, ξ₀ ≤ x →
        |-deriv V x + γ * (1 - V x) - K₀ * Real.exp (-(lam * x))| ≤
          Kz * Real.exp (-((lam + ε) * x))) := by
  have hc0 : 0 ≤ c := by linarith
  obtain ⟨γ, ρ, hγ, hρ, hcγ, hrγ⟩ := exists_W_roots hd hr c
  obtain ⟨ν₁, M₁, hν₁, hM₁⟩ := lvWave_one_sub_V_le_exp hd hr ha0 ha1 hβ.le hc0 hlam h hmono
    fun ξ hξ => (hb ξ hξ).2
  obtain ⟨a₀, ε₁, KU, ξ₁, ha₀, hε₁, hUa⟩ :=
    lvWave_tail_U hd hr ha0 ha1 hβ.le hsum hprod hlam hLam h hmono hκ hb
  obtain ⟨-, -, hbU, hbV⟩ := lvWave_bounds h hmono
  obtain ⟨hV1, hV2⟩ := hasDerivAt_of_contDiff_two h.2.1
  have hvs := lvVStar_nonneg (b := β) ha0 ha1
  have hV01 : ∀ x, 0 ≤ V x ∧ V x ≤ 1 := fun x => ⟨by linarith [(hbV x).1], (hbV x).2.le⟩
  have hus : ∀ x, U x ≤ lvUStar a β := fun x => (hbU x).2.le
  set ξ₀ := max (max ξ₁ ξs) 0 with hξ₀
  have hξ₀0 : 0 ≤ ξ₀ := le_max_right _ _
  have hξ₀s : ξs ≤ ξ₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hξ₀1 : ξ₁ ≤ ξ₀ := (le_max_left _ _).trans (le_max_left _ _)
  -- the functions
  set W : ℝ → ℝ := fun x => 1 - V x with hW
  set W' : ℝ → ℝ := fun x => -deriv V x with hW'
  set Z : ℝ → ℝ := fun x => -deriv V x + γ * (1 - V x) with hZ
  set Z' : ℝ → ℝ := fun x => -deriv (deriv V) x + γ * -deriv V x with hZ'
  set g : ℝ → ℝ := fun x => -(r * β * U x * V x) - r * (1 - V x) ^ 2 with hg
  have hWd : ∀ x, ξ₀ ≤ x → HasDerivAt W (W' x) x := fun x _ => by
    simpa [hW, hW'] using (hV1 x).const_sub 1
  have hWZ : ∀ x, ξ₀ ≤ x → W' x = Z x - γ * W x := fun x _ => by simp only [hW, hW', hZ]; ring
  have hZd : ∀ x, ξ₀ ≤ x → HasDerivAt Z (Z' x) x := fun x _ =>
    (hV2 x).neg.add (((hV1 x).const_sub 1).const_mul γ) |>.congr_deriv (by simp [hZ'])
  have hZe : ∀ x, ξ₀ ≤ x → Z' x = ρ * Z x + g x / d := fun x _ => lvW_Zeq hd hcγ hrγ h x
  have hW01 : ∀ x, 0 ≤ W x ∧ W x ≤ 1 := fun x => ⟨by simp only [hW]; linarith [(hV01 x).2],
    by simp only [hW]; linarith [(hV01 x).1]⟩
  have hU0 : ∀ x, 0 ≤ U x := fun x => (hbU x).1.le
  -- `g ≤ 0`, `|g| ≤ rβu⋆ + r`, `|g| ≤ rβCe^{−λx} + rW²`
  have hgneg : ∀ x, g x ≤ 0 := fun x => by
    simp only [hg]
    have := mul_nonneg (mul_nonneg (mul_nonneg hr.le hβ.le) (hU0 x)) (hV01 x).1
    nlinarith [sq_nonneg (1 - V x)]
  have hgabs : ∀ x, |g x| = r * β * U x * V x + r * W x ^ 2 := fun x => by
    rw [abs_of_nonpos (hgneg x)]; simp only [hg, hW]; ring
  have hgB : ∀ x, ξ₀ ≤ x → |g x / d| ≤ (r * β * lvUStar a β + r) / d := fun x _ => by
    rw [abs_div, abs_of_pos hd, hgabs]
    apply div_le_div_of_nonneg_right _ hd.le
    have h1 : r * β * U x * V x ≤ r * β * lvUStar a β := by
      have := mul_le_mul (hus x) (hV01 x).2 (hV01 x).1 ((hU0 x).trans (hus x))
      nlinarith [mul_nonneg hr.le hβ.le]
    have h2 : r * W x ^ 2 ≤ r := by
      have : W x ^ 2 ≤ 1 := by nlinarith [hW01 x]
      nlinarith
    linarith
  have hC0 : 0 ≤ C := by
    have h1 := (hU0 ξ₀).trans (hb ξ₀ hξ₀s).2
    by_contra hn; push Not at hn
    have := mul_neg_of_neg_of_pos hn (Real.exp_pos (-(lam * ξ₀))); linarith
  have hgl : ∀ x, ξ₀ ≤ x → |g x| ≤ (r * β * C) * Real.exp (-(lam * x)) + r * W x ^ 2 :=
    fun x hx => by
      rw [hgabs]
      have hUx := (hb x (hξ₀s.trans hx)).2
      have := mul_le_mul hUx (hV01 x).2 (hV01 x).1 (by positivity)
      nlinarith [mul_nonneg hr.le hβ.le]
  -- `Z` is bounded and nonnegative
  have hZB := bounded_of_W (B := 1) hρ hWd hWZ hZd hZe hgB (fun x _ => by
    obtain ⟨h1, h2⟩ := hW01 x
    rw [abs_le]; constructor <;> linarith)
  have hZ0 := nonneg_of_backward hρ hZd hZe
    (fun x _ => div_nonpos_of_nonpos_of_nonneg (hgneg x) hd.le) hZB
  -- the bootstrap: `W ≤ Me^{−τx}`, `τ = (3/4)min(λ, γ)`
  set m := min lam γ with hm
  have hm0 : 0 < m := lt_min hlam hγ
  have hM₁0 : 0 ≤ M₁ := by
    have := hM₁ 0 le_rfl
    simp only [mul_zero, neg_zero, Real.exp_zero, mul_one] at this
    linarith [(hV01 0).2]
  obtain ⟨M, hM0, hWM⟩ :=
      W_le_exp_bootstrap (A := r * β * C) (lam := lam) hρ hd (by positivity) hr.le hξ₀0
    hWd hWZ hZd hZe hZB (fun x _ => (hW01 x).1) hgl (τ := 3 / 4 * m)
    (by linarith [min_le_right lam γ]) (by linarith [min_le_left lam γ]) (by positivity) hν₁
    hM₁0 (fun x hx => hM₁ x (hξ₀0.trans hx))
  -- `|g| ≤ (rβC + rM²) e^{−ρ'x}` and the bound on `Z`
  set ρ' := min lam (3 / 2 * m) with hρ'
  have hgρ : ∀ x, ξ₀ ≤ x → |g x / d| ≤ (r * β * C + r * M ^ 2) / d * Real.exp (-(ρ' * x)) := by
    intro x hx
    have hx0 : 0 ≤ x := hξ₀0.trans hx
    have e1 : Real.exp (-(lam * x)) ≤ Real.exp (-(ρ' * x)) :=
      expNeg_le_expNeg (min_le_left _ _) hx0
    have e2 : W x ^ 2 ≤ M ^ 2 * Real.exp (-(ρ' * x)) := by
      have h2 : W x ^ 2 ≤ (M * Real.exp (-(3 / 4 * m * x))) ^ 2 :=
        pow_le_pow_left₀ (hW01 x).1 (hWM x hx) 2
      have h3 : Real.exp (-(3 / 4 * m * x)) ^ 2 ≤ Real.exp (-(ρ' * x)) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by push_cast; nlinarith [min_le_right lam (3 / 2 * m)])
      nlinarith [sq_nonneg M]
    rw [abs_div, abs_of_pos hd, div_le_iff₀ hd]
    have := hgl x hx
    calc |g x| ≤ (r * β * C) * Real.exp (-(lam * x)) + r * W x ^ 2 := this
      _ ≤ (r * β * C) * Real.exp (-(ρ' * x)) + r * (M ^ 2 * Real.exp (-(ρ' * x))) := by
          gcongr
      _ = (r * β * C + r * M ^ 2) / d * Real.exp (-(ρ' * x)) * d := by field_simp
  have hρ'0 : 0 < ρ' := lt_min hlam (by positivity)
  have hZρ := backward_decay hρ (by linarith) hZd hZe hgρ hZB
  -- the leading term when `λ ≤ γ`
  set K₀ := r * β * a₀ / (d * (ρ + lam)) with hK₀
  have hK₀ : 0 < K₀ := by positivity
  set Kz₁ := (r * β * C + r * M ^ 2) / d / (ρ + ρ') with hKz₁
  have hlead : ∃ Kz₂, lam ≤ γ → ∀ x, ξ₀ ≤ x →
      |-deriv V x + γ * (1 - V x) - K₀ * Real.exp (-(lam * x))| ≤
        Kz₂ * Real.exp (-((lam + min ε₁ (lam / 2)) * x)) := by
    by_cases hlγ : lam ≤ γ
    · obtain ⟨Kz₂, hKz₂⟩ := lead_term (U := U) (W := W) hρ hd hlam hr.le hβ.le hε₁ hC0 hM0
        hZd hZe hZB (fun x _ => by simp only [hg, hW]; ring)
        (fun x hx => (hUa x (hξ₀1.trans hx)).1) (fun x hx => ⟨hU0 x, (hb x (hξ₀s.trans hx)).2⟩)
        (fun x hx => ⟨(hW01 x).1, by have := hWM x hx; rwa [hm, min_eq_left hlγ] at this⟩) hξ₀0
      exact ⟨Kz₂, fun _ => hKz₂⟩
    · exact ⟨0, fun h' => absurd h' hlγ⟩
  obtain ⟨Kz₂, hKz₂⟩ := hlead
  refine ⟨γ, ρ, ξ₀, M, max Kz₁ Kz₂, K₀, min ε₁ (lam / 2), hγ, hρ, hcγ, hrγ, hξ₀0, hξ₀s,
    lt_min hε₁ (half_pos hlam), hK₀, hZ0, fun x hx => ?_, hWM, fun hlγ x hx => ?_⟩
  · exact (le_abs_self _).trans ((hZρ x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · exact (hKz₂ hlγ x hx).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end ReactionDiffusionLib.LV

end
