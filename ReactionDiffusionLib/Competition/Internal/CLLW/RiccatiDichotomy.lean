/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp

/-!
# A perturbed Riccati equation with two equilibria

If `β < α` and `ℓ' = −(ℓ − α)(ℓ − β) + g(ξ)` on `[ξ₀, ∞)` with `g(ξ) → 0`, then `ℓ` converges
to `α` or to `β` as `ξ → ∞`. This is the trapping and blow-up argument in the proof of
Lemma 3.7 of the note "`c_LLW < 2`" (K.-Y. Lam, December 2026), stated for a general `ℓ`.

For `0 < θ < (α − β)/2` and `|g| < θ²/2`, the levels `α ± θ` and `β ± θ` are barriers: `ℓ`
does not cross `α + θ` or `β − θ` upwards and does not cross `α − θ` or `β + θ` downwards. Below
`β − θ`, `ℓ' ≤ −(ℓ − β)²/2`, so `ℓ` would reach `−∞` at a finite point; between `β + θ` and
`α − θ`, and above `α + θ`, `|ℓ'| ≥ θ²/2`, so `ℓ` enters `[α − θ, α + θ]`.

## Main statements

* `ReactionDiffusionLib.Competition.Internal.riccati_dichotomy`
-/

public section

namespace ReactionDiffusionLib.Competition.Internal

open Filter Topology Set

/-- A level `c` that `ℓ` can meet only with negative slope is not crossed upwards. -/
private theorem le_of_barrier {ℓ F : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ x, a ≤ x → HasDerivAt ℓ (F x) x)
    (hbar : ∀ x, a ≤ x → ℓ x = c → F x < 0) (ha : ℓ a ≤ c) :
    ∀ x, a ≤ x → ℓ x ≤ c := by
  intro x hx
  have hcont : ContinuousOn ℓ (Icc a x) :=
    fun y hy ↦ (hd y hy.1).continuousAt.continuousWithinAt
  exact image_le_of_deriv_right_lt_deriv_boundary' (f := ℓ) (f' := F) (B := fun _ ↦ c)
    (B' := fun _ ↦ 0) hcont (fun y hy ↦ (hd y hy.1).hasDerivWithinAt) ha continuousOn_const
    (fun y _ ↦ hasDerivWithinAt_const _ _ _) (fun y hy h ↦ hbar y hy.1 h) ⟨hx, le_rfl⟩

/-- A level `c` that `ℓ` can meet only with positive slope is not crossed downwards. -/
private theorem ge_of_barrier {ℓ F : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ x, a ≤ x → HasDerivAt ℓ (F x) x)
    (hbar : ∀ x, a ≤ x → ℓ x = c → 0 < F x) (ha : c ≤ ℓ a) :
    ∀ x, a ≤ x → c ≤ ℓ x := by
  have h := le_of_barrier (ℓ := fun x ↦ -ℓ x) (F := fun x ↦ -F x) (a := a) (c := -c)
    (fun x hx ↦ (hd x hx).neg)
    (fun x hx h ↦ by
      have := hbar x hx (by linarith)
      linarith)
    (by linarith)
  intro x hx
  have := h x hx
  linarith

/-- Integrated upper bound on the derivative. -/
private theorem le_of_deriv_le {ℓ F : ℝ → ℝ} {a m : ℝ}
    (hd : ∀ x, a ≤ x → HasDerivAt ℓ (F x) x)
    (hF : ∀ x, a ≤ x → F x ≤ m) : ∀ x, a ≤ x → ℓ x ≤ ℓ a + m * (x - a) := by
  intro x hx
  have hcont : ContinuousOn ℓ (Icc a x) :=
    fun y hy ↦ (hd y hy.1).continuousAt.continuousWithinAt
  have hB : ∀ y, HasDerivAt (fun y ↦ ℓ a + m * (y - a)) m y := fun y ↦ by
    simpa using (((hasDerivAt_id y).sub_const a).const_mul m).const_add (ℓ a)
  exact image_le_of_deriv_right_le_deriv_boundary (f := ℓ) (f' := F)
    (B := fun y ↦ ℓ a + m * (y - a)) (B' := fun _ ↦ m) hcont
    (fun y hy ↦ (hd y hy.1).hasDerivWithinAt) (by simp)
    (fun y _ ↦ (hB y).continuousAt.continuousWithinAt)
    (fun y _ ↦ (hB y).hasDerivWithinAt) (fun y hy ↦ hF y hy.1) ⟨hx, le_rfl⟩

/-- Integrated lower bound on the derivative. -/
private theorem ge_of_le_deriv {ℓ F : ℝ → ℝ} {a m : ℝ}
    (hd : ∀ x, a ≤ x → HasDerivAt ℓ (F x) x)
    (hF : ∀ x, a ≤ x → m ≤ F x) : ∀ x, a ≤ x → ℓ a + m * (x - a) ≤ ℓ x := by
  have h := le_of_deriv_le (ℓ := fun x ↦ -ℓ x) (F := fun x ↦ -F x) (a := a) (m := -m)
    (fun x hx ↦ (hd x hx).neg) (fun x hx ↦ by have := hF x hx; linarith)
  intro x hx
  have := h x hx
  linarith

/-- **The perturbed Riccati equation, one scale.** If `β < α`, `0 < θ`, `2θ < α − β`,
`ℓ' = −(ℓ − α)(ℓ − β) + g` on `[ξ₀, ∞)` and `g → 0`, then eventually `|ℓ − α| ≤ θ`, or
eventually `|ℓ − β| ≤ θ`. -/
theorem riccati_dichotomy_of_pos {ℓ g : ℝ → ℝ} {α β θ ξ₀ : ℝ}
    (hd : ∀ x, ξ₀ ≤ x → HasDerivAt ℓ (-(ℓ x - α) * (ℓ x - β) + g x) x)
    (hg : Tendsto g atTop (𝓝 0)) (hθ : 0 < θ) (hθD : 2 * θ < α - β) :
    (∀ᶠ x in atTop, |ℓ x - α| ≤ θ) ∨ (∀ᶠ x in atTop, |ℓ x - β| ≤ θ) := by
  set F : ℝ → ℝ := fun x ↦ -(ℓ x - α) * (ℓ x - β) + g x with hF_def
  have hθ2 : 0 < θ ^ 2 / 2 := by positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hg (θ ^ 2 / 2) hθ2
  set x₀ := max ξ₀ N with hx₀_def
  have hg' : ∀ x, x₀ ≤ x → |g x| < θ ^ 2 / 2 := fun x hx ↦ by
    have := hN x (le_trans (le_max_right _ _) hx)
    rwa [Real.dist_eq, sub_zero] at this
  have hd' : ∀ x, x₀ ≤ x → HasDerivAt ℓ (F x) x :=
    fun x hx ↦ hd x (le_trans (le_max_left _ _) hx)
  -- restriction of the hypotheses to `[x₁, ∞)` for `x₁ ≥ x₀`
  have hdr : ∀ x₁, x₀ ≤ x₁ → ∀ x, x₁ ≤ x → HasDerivAt ℓ (F x) x :=
    fun x₁ h₁ x hx ↦ hd' x (le_trans h₁ hx)
  have hgr : ∀ x₁, x₀ ≤ x₁ → ∀ x, x₁ ≤ x → |g x| < θ ^ 2 / 2 :=
    fun x₁ h₁ x hx ↦ hg' x (le_trans h₁ hx)
  -- Step 1: `ℓ ≥ β − θ` on `[x₀, ∞)` (no blow-down)
  have hstep1 : ∀ x, x₀ ≤ x → β - θ ≤ ℓ x := by
    intro x₁ hx₁
    by_contra hlt
    push Not at hlt
    set c₁ := ℓ x₁ with hc₁
    -- `ℓ ≤ c₁` on `[x₁, ∞)`
    have hbelow : ∀ x, x₁ ≤ x → ℓ x ≤ c₁ := by
      refine le_of_barrier (hdr x₁ hx₁) (fun x hx hx' ↦ ?_) le_rfl
      have hgx := abs_lt.1 (hgr x₁ hx₁ x hx)
      simp only [hF_def, hx']
      nlinarith
    -- `ℓ' ≤ −(β − ℓ)²/2` there
    have hFle : ∀ x, x₁ ≤ x → F x ≤ -((β - ℓ x) ^ 2) / 2 := by
      intro x hx
      have hgx := abs_lt.1 (hgr x₁ hx₁ x hx)
      have hlx := hbelow x hx
      simp only [hF_def]
      nlinarith
    -- `ψ = 1/(β − ℓ)` decreases with slope `≤ −1/2`
    have hpos : ∀ x, x₁ ≤ x → 0 < β - ℓ x := fun x hx ↦ by
      have := hbelow x hx; linarith
    have hψ : ∀ x, x₁ ≤ x → HasDerivAt (fun y ↦ (β - ℓ y)⁻¹)
        (-(-F x) / (β - ℓ x) ^ 2) x := fun x hx ↦
      (((hasDerivAt_const x β).sub (hdr x₁ hx₁ x hx)).fun_inv (hpos x hx).ne').congr_deriv
        (by simp only [Pi.sub_apply]; ring)
    have hψle := le_of_deriv_le hψ (m := -1 / 2) (fun x hx ↦ by
      have h1 := hFle x hx
      have h2 := hpos x hx
      rw [neg_neg, div_le_iff₀ (by positivity)]
      linarith)
    set y := x₁ + 2 * (β - ℓ x₁)⁻¹ + 2 with hy
    have hy₁ : x₁ ≤ y := by
      have := (inv_pos.2 (hpos x₁ le_rfl)); rw [hy]; linarith
    have h1 := hψle y hy₁
    have h2 := inv_pos.2 (hpos y hy₁)
    rw [hy] at h1
    linarith
  by_cases hcase : ∃ x₂, x₀ ≤ x₂ ∧ β + θ ≤ ℓ x₂
  · left
    obtain ⟨x₂, hx₂, hℓx₂⟩ := hcase
    -- `ℓ ≥ β + θ` on `[x₂, ∞)`
    have habove : ∀ x, x₂ ≤ x → β + θ ≤ ℓ x := by
      refine ge_of_barrier (hdr x₂ hx₂) (fun x hx hx' ↦ ?_) hℓx₂
      have hgx := abs_lt.1 (hgr x₂ hx₂ x hx)
      simp only [hF_def, hx']
      nlinarith
    -- Step a: `ℓ` reaches `α + θ`
    obtain ⟨x₃, hx₃, hℓx₃⟩ : ∃ x₃, x₂ ≤ x₃ ∧ ℓ x₃ ≤ α + θ := by
      by_contra hno
      push Not at hno
      have hFle : ∀ x, x₂ ≤ x → F x ≤ -(θ ^ 2 / 2) := by
        intro x hx
        have hgx := abs_lt.1 (hgr x₂ hx₂ x hx)
        have hlx := hno x hx
        simp only [hF_def]
        nlinarith
      have hlin := le_of_deriv_le (hdr x₂ hx₂) hFle
      have hpos : 0 < ℓ x₂ - α := by linarith [hno x₂ le_rfl]
      set y := x₂ + 2 * (ℓ x₂ - α) / θ ^ 2 with hy
      have hy₂ : x₂ ≤ y := by
        have : 0 ≤ 2 * (ℓ x₂ - α) / θ ^ 2 := by positivity
        rw [hy]; linarith
      have h1 := hlin y hy₂
      have h2 := hno y hy₂
      have h3 : -(θ ^ 2 / 2) * (y - x₂) = -(ℓ x₂ - α) := by
        rw [hy]; field_simp; ring
      linarith
    have hx₃₀ : x₀ ≤ x₃ := le_trans hx₂ hx₃
    have hup : ∀ x, x₃ ≤ x → ℓ x ≤ α + θ := by
      refine le_of_barrier (hdr x₃ hx₃₀) (fun x hx hx' ↦ ?_) hℓx₃
      have hgx := abs_lt.1 (hgr x₃ hx₃₀ x hx)
      simp only [hF_def, hx']
      nlinarith
    -- Step b: `ℓ` reaches `α − θ`
    obtain ⟨x₄, hx₄, hℓx₄⟩ : ∃ x₄, x₃ ≤ x₄ ∧ α - θ ≤ ℓ x₄ := by
      by_contra hno
      push Not at hno
      have hFge : ∀ x, x₃ ≤ x → θ ^ 2 / 2 ≤ F x := by
        intro x hx
        have hgx := abs_lt.1 (hgr x₃ hx₃₀ x hx)
        have hlx := hno x hx
        have hlx' := habove x (le_trans hx₃ hx)
        simp only [hF_def]
        nlinarith [mul_nonneg (show (0 : ℝ) ≤ α - ℓ x - θ by linarith)
          (show (0 : ℝ) ≤ ℓ x - β - θ by linarith)]
      have hlin := ge_of_le_deriv (hdr x₃ hx₃₀) hFge
      have hpos : 0 < α - ℓ x₃ := by linarith [hno x₃ le_rfl]
      set y := x₃ + 2 * (α - ℓ x₃) / θ ^ 2 with hy
      have hy₃ : x₃ ≤ y := by
        have : 0 ≤ 2 * (α - ℓ x₃) / θ ^ 2 := by positivity
        rw [hy]; linarith
      have h1 := hlin y hy₃
      have h2 := hno y hy₃
      have h3 : θ ^ 2 / 2 * (y - x₃) = α - ℓ x₃ := by
        rw [hy]; field_simp; ring
      linarith
    have hx₄₀ : x₀ ≤ x₄ := le_trans hx₃₀ hx₄
    have hdown : ∀ x, x₄ ≤ x → α - θ ≤ ℓ x := by
      refine ge_of_barrier (hdr x₄ hx₄₀) (fun x hx hx' ↦ ?_) hℓx₄
      have hgx := abs_lt.1 (hgr x₄ hx₄₀ x hx)
      simp only [hF_def, hx']
      nlinarith
    filter_upwards [eventually_ge_atTop x₄] with x hx
    rw [abs_le]
    constructor
    · linarith [hdown x hx]
    · linarith [hup x (le_trans hx₄ hx)]
  · right
    push Not at hcase
    filter_upwards [eventually_ge_atTop x₀] with x hx
    rw [abs_le]
    constructor
    · linarith [hstep1 x hx]
    · linarith [hcase x hx]

/-- **The perturbed Riccati equation.** If `β < α`, `ℓ' = −(ℓ − α)(ℓ − β) + g` on `[ξ₀, ∞)`
and `g(ξ) → 0` as `ξ → ∞`, then `ℓ` converges to `α` or to `β`. -/
theorem riccati_dichotomy {ℓ g : ℝ → ℝ} {α β ξ₀ : ℝ} (hαβ : β < α)
    (hd : ∀ x, ξ₀ ≤ x → HasDerivAt ℓ (-(ℓ x - α) * (ℓ x - β) + g x) x)
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto ℓ atTop (𝓝 α) ∨ Tendsto ℓ atTop (𝓝 β) := by
  set θ₀ := (α - β) / 4 with hθ₀
  have hθ₀pos : 0 < θ₀ := by rw [hθ₀]; linarith
  have hθ₀D : 2 * θ₀ < α - β := by rw [hθ₀]; linarith
  -- at a smaller scale `θ ≤ θ₀` the alternative is the same as at `θ₀`
  have hsmall : ∀ ε, 0 < ε → 0 < min (ε / 2) θ₀ ∧ 2 * min (ε / 2) θ₀ < α - β ∧
      min (ε / 2) θ₀ < ε ∧ min (ε / 2) θ₀ ≤ θ₀ := fun ε hε ↦
    ⟨lt_min (by linarith) hθ₀pos, by linarith [min_le_right (ε / 2) θ₀],
      by linarith [min_le_left (ε / 2) θ₀], min_le_right _ _⟩
  rcases riccati_dichotomy_of_pos hd hg hθ₀pos hθ₀D with hA | hB
  · left
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨h1, h2, h3, h4⟩ := hsmall ε hε
    rcases riccati_dichotomy_of_pos hd hg h1 h2 with h | h
    · filter_upwards [h] with x hx
      rw [Real.dist_eq]; linarith
    · exfalso
      obtain ⟨x, hx1, hx2⟩ := (h.and hA).exists
      rw [abs_le] at hx1 hx2
      linarith [hx1.1, hx2.2]
  · right
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨h1, h2, h3, h4⟩ := hsmall ε hε
    rcases riccati_dichotomy_of_pos hd hg h1 h2 with h | h
    · exfalso
      obtain ⟨x, hx1, hx2⟩ := (h.and hB).exists
      rw [abs_le] at hx1 hx2
      linarith [hx1.1, hx2.2]
    · filter_upwards [h] with x hx
      rw [Real.dist_eq]; linarith

end ReactionDiffusionLib.Competition.Internal

end
