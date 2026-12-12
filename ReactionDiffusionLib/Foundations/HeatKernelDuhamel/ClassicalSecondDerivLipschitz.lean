/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.UnitStepRepresentation

/-!
# Bootstrap, step 3: `w_xx` is uniformly Lipschitz in space

If `g` is `L_g`-Lipschitz in `x`, differentiable in `x` with `g_x` `L_{gx}`-Lipschitz, then

    |w_xx(t, z₁) − w_xx(t, z₂)| ≤ (L₁ + 2 L_{gx})/√(πD) · |z₁ − z₂|

with `L₁` the Lipschitz constant of `w_x` (`classical_wxx_lipschitz`). Proof: the unit-step
representation (`classical_duhamel_unitStep`) passes to `δ_k δ_h w` (`isUnitStepRep_diff` twice),
with data bounded by `L₁` and source bounded by `L_{gx}`; `isUnitStepRep_lip` gives a Lipschitz
bound uniform in `h`, `k`; let `h → 0`, then `k → 0`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

theorem continuous_diffQuot {k : ℝ} {f : ℝ → ℝ} (hf : Continuous f) : Continuous
    (diffQuot k f) := by
  unfold diffQuot; fun_prop

theorem hasDerivAt_diffQuot {k x : ℝ} {f f' : ℝ → ℝ} (hf : ∀ y, HasDerivAt f (f' y) y) :
    HasDerivAt (diffQuot k f) (diffQuot k f' x) x := by
  unfold diffQuot
  have h1 := (hf (x + k)).comp x ((hasDerivAt_id x).add_const k)
  exact ((h1.sub (hf x)).const_mul k⁻¹).congr_deriv (by simp)

theorem abs_diffQuot_le_of_lip {f : ℝ → ℝ} {K : ℝ} (hK : ∀ x y, |f x - f y| ≤ K * |x - y|)
    (hK0 : 0 ≤ K) (k x : ℝ) : |diffQuot k f x| ≤ K := by
  rcases eq_or_ne k 0 with h0 | hk
  · simp [diffQuot, h0, hK0]
  simp only [diffQuot]
  rw [abs_mul, abs_inv, inv_mul_le_iff₀ (abs_pos.2 hk)]
  have := hK (x + k) x
  rw [show x + k - x = k by ring] at this
  linarith [mul_comm K |k|]

theorem tendsto_diffQuot {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    Tendsto (fun k => diffQuot k f x) (𝓝[≠] 0) (𝓝 f') := by
  have := hf.tendsto_slope_zero
  simpa only [smul_eq_mul, diffQuot] using this

theorem classical_wxx_lipschitz {D c M F Lg Lgx : ℝ} (hD : 0 < D)
    {w wt wx wxx g gx : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x)
    (hgL : ∀ τ x y, |g τ x - g τ y| ≤ Lg * |x - y|)
    (hgx : ∀ τ x, HasDerivAt (g τ) (gx τ x) x)
    (hgxL : ∀ τ x y, |gx τ x - gx τ y| ≤ Lgx * |x - y|) (t z₁ z₂ : ℝ) :
    |wxx t z₁ - wxx t z₂| ≤
      (((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D) + 2 * Lgx) / √(π * D) * |z₁ - z₂| := by
  set L := (M + 2 * F) / √(π * D)
  set L₁ := (L + 2 * Lg) / √(π * D)
  set K₂ := (L₁ + 2 * Lgx) / √(π * D)
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0 0)
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0 0)
  have hLg0 : 0 ≤ Lg := by
    have := (abs_nonneg _).trans (hgL 0 1 0); norm_num at this; exact this
  have hLgx0 : 0 ≤ Lgx := by
    have := (abs_nonneg _).trans (hgxL 0 1 0); norm_num at this; exact this
  have hL0 : 0 ≤ L := by positivity
  have hL₁0 : 0 ≤ L₁ := by positivity
  set g' : ℝ → ℝ → ℝ := fun σ x => g (σ + (t - 1)) x
  have cg' : Continuous (uncurry g') :=
    cg.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1 + (t - 1), p.2))
  have cw1 : Continuous (w (t - 1)) := cw.comp (Continuous.prodMk_right (t - 1))
  have hr0 : IsUnitStepRep D c (w t) (w (t - 1)) g' := fun z =>
    classical_duhamel_unitStep hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq t z
  have hwxb := classical_wx_bound hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq
  have hwxl := classical_wx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL
  -- the second-level Lipschitz bound, uniform in `h`, `k`
  have hlev : ∀ h k, h ≠ 0 → k ≠ 0 →
      |diffQuot k (diffQuot h (w t)) z₁ - diffQuot k (diffQuot h (w t)) z₂| ≤ K₂ * |z₁ - z₂| := by
    intro h k hh hk
    have hr1 := isUnitStepRep_diff (A := M) (B := F) hD hh hr0 cw1 cg' (hM _) (fun σ x => hF _ _)
    have cq1 : Continuous (uncurry fun σ => diffQuot h (g' σ)) := by
      unfold diffQuot
      exact continuous_const.mul ((cg'.comp (by fun_prop : Continuous fun p : ℝ × ℝ =>
        (p.1, p.2 + h))).sub cg')
    have hr2 := isUnitStepRep_diff (A := L) (B := Lg) hD hk hr1 (continuous_diffQuot cw1) cq1
      (fun x => abs_slope_le_of_deriv (hwx (t - 1)) (hwxb (t - 1)) h x)
      (fun σ x => abs_diffQuot_le_of_lip (fun a b => hgL _ a b) hLg0 h x)
    have cq2 : Continuous (uncurry fun σ => diffQuot k (diffQuot h (g' σ))) := by
      change Continuous fun p : ℝ × ℝ => diffQuot k (diffQuot h (g' p.1)) p.2
      simp only [diffQuot]
      have h1 : Continuous fun p : ℝ × ℝ => g' p.1 (p.2 + k + h) :=
        cg'.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + k + h))
      have h2 : Continuous fun p : ℝ × ℝ => g' p.1 (p.2 + k) :=
        cg'.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + k))
      have h3 : Continuous fun p : ℝ × ℝ => g' p.1 (p.2 + h) :=
        cg'.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2 + h))
      have h4 : Continuous fun p : ℝ × ℝ => g' p.1 p.2 := cg'
      exact continuous_const.mul ((continuous_const.mul (h1.sub h2)).sub
        (continuous_const.mul (h3.sub h4)))
    refine isUnitStepRep_lip hD hr2 (continuous_diffQuot (continuous_diffQuot cw1)) cq2
      (fun x => abs_slope_le_of_deriv (fun y => hasDerivAt_diffQuot (hwx (t - 1)))
        (fun y => abs_diffQuot_le_of_lip (fun a b => hwxl (t - 1) a b) hL₁0 h y) k x)
      (fun σ x => abs_slope_le_of_deriv (fun y => hasDerivAt_diffQuot (hgx _))
        (fun y => abs_diffQuot_le_of_lip (fun a b => hgxL _ a b) hLgx0 h y) k x) z₁ z₂
  -- `h → 0`
  have hlev1 : ∀ k, k ≠ 0 → |diffQuot k (wx t) z₁ - diffQuot k (wx t) z₂| ≤ K₂ * |z₁ - z₂| := by
    intro k hk
    have hlim : ∀ z,
        Tendsto (fun h => diffQuot k (diffQuot h (w t)) z) (𝓝[≠] 0) (𝓝 (diffQuot k (wx t) z)) := by
      intro z
      simp only [diffQuot]
      exact ((tendsto_diffQuot (hwx t (z + k))).sub (tendsto_diffQuot (hwx t z))).const_mul k⁻¹
    exact le_of_tendsto ((hlim z₁).sub (hlim z₂)).abs
      (eventually_nhdsWithin_of_forall fun h hh => hlev h k (Set.mem_compl_singleton_iff.1 hh)
        hk)
  -- `k → 0`
  exact le_of_tendsto ((tendsto_diffQuot (hwxx t z₁)).sub (tendsto_diffQuot (hwxx t z₂))).abs
    (eventually_nhdsWithin_of_forall fun k hk => hlev1 k (Set.mem_compl_singleton_iff.1 hk))

/-- **Time modulus of `w_xx`** (scalar form): for all `δ, δ₁ > 0`,
`|w_xx(t₂, y) − w_xx(t₁, y)| ≤ 2 ε₁/δ + 2 K₂ δ`, `ε₁ = 2 ε/δ₁ + 2 L₁ δ₁`, with `ε` the time
modulus of `w`, `L₁`, `K₂` the Lipschitz constants of `w_x`, `w_xx`. -/
theorem classical_wxx_timeModulus {D c M F Lg Lgx : ℝ} (hD : 0 < D)
    {w wt wx wxx g gx : ℝ → ℝ → ℝ}
    (cw : Continuous (uncurry w)) (cwt : Continuous (uncurry wt))
    (cwx : Continuous (uncurry wx)) (cwxx : Continuous (uncurry wxx))
    (cg : Continuous (uncurry g))
    (hwt : ∀ τ x, HasDerivAt (fun τ => w τ x) (wt τ x) τ)
    (hwx : ∀ τ x, HasDerivAt (w τ) (wx τ x) x) (hwxx : ∀ τ x, HasDerivAt (wx τ) (wxx τ x) x)
    (hM : ∀ τ x, |w τ x| ≤ M) (hF : ∀ τ x, |g τ x| ≤ F)
    (heq : ∀ τ x, wt τ x = D * wxx τ x + c * wx τ x + g τ x)
    (hgL : ∀ τ x y, |g τ x - g τ y| ≤ Lg * |x - y|)
    (hgx : ∀ τ x, HasDerivAt (g τ) (gx τ x) x)
    (hgxL : ∀ τ x y, |gx τ x - gx τ y| ≤ Lgx * |x - y|) {t₁ t₂ δ δ₁ : ℝ} (h12 : t₁ < t₂)
    (hδ : 0 < δ) (hδ₁ : 0 < δ₁) (y : ℝ) :
    |wxx t₂ y - wxx t₁ y| ≤
      2 * (2 * ((M + 2 * F) / √(π * D) * (|c| * (t₂ - t₁) +
        2 * (D * (t₂ - t₁)) / √(π * (D * (t₂ - t₁)))) + F * (t₂ - t₁)) / δ₁ +
        2 * (((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D)) * δ₁) / δ +
      2 * ((((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D) + 2 * Lgx) / √(π * D)) * δ := by
  set K₂ := (((M + 2 * F) / √(π * D) + 2 * Lg) / √(π * D) + 2 * Lgx) / √(π * D)
  refine abs_deriv_le_of_small (f := fun z => wx t₂ z - wx t₁ z) hδ
    (fun z => (hwxx t₂ z).sub (hwxx t₁ z))
    (fun z => classical_wx_timeModulus hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL h12 hδ₁ z)
    (fun z₁ z₂ => ?_) y
  have a := classical_wxx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL hgx hgxL
    t₂ z₁ z₂
  have b := classical_wxx_lipschitz hD cw cwt cwx cwxx cg hwt hwx hwxx hM hF heq hgL hgx hgxL
    t₁ z₁ z₂
  calc |wxx t₂ z₁ - wxx t₁ z₁ - (wxx t₂ z₂ - wxx t₁ z₂)|
      = |(wxx t₂ z₁ - wxx t₂ z₂) - (wxx t₁ z₁ - wxx t₁ z₂)| := by ring_nf
    _ ≤ |wxx t₂ z₁ - wxx t₂ z₂| + |wxx t₁ z₁ - wxx t₁ z₂| := abs_sub _ _
    _ ≤ K₂ * |z₁ - z₂| + K₂ * |z₁ - z₂| := add_le_add a b
    _ = 2 * K₂ * |z₁ - z₂| := by ring

end ReactionDiffusionLib.Heat
