/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.KRApply

/-!
# Krein–Rutman through a power of the operator (internal)

Let `X = absSpace E` be a closed subspace of `C(S)` (`S` compact) and `P : X → X` a positive
compact operator some power `P^n` (`n ≥ 1`) of which is strongly positive. If `P w = ρ w` with
`ρ > 0` and `w > 0`, then (`exists_gap_of_pow`):

* every eigenvector of `P` for `ρ` is a multiple of `w` (geometric simplicity);
* some `ε > 0` has `|z| ≤ ρ − ε` for every complex eigenvalue `z ≠ ρ` of `P`.

Proof: the strong Krein–Rutman theorem (`Ch02Eig.exists_pos_eigen`) for `Q = P^n`; `w` is a
positive eigenvector of `Q`, so `ρ^n` is the principal eigenvalue of `Q`; an eigenpair of `P` for
`z` is one of `Q` for `z^n` (`pow_eigenpair`); if `z^n = ρ^n`, the real and imaginary parts are
multiples of `w`, which forces `z = ρ`; otherwise `|z|^n < ρ^n − ε₀` (uniform gap of `Q`), and
Bernoulli's inequality gives the uniform bound for `|z|`.

`strongPos_closure`: strong positivity of `P^n` on `X` from strong positivity on `E` and liftable
minorants (`v ∈ E`, `0 ≤ v ≤ y`, `v ≠ 0`) of the nonnegative nonzero elements of `X`.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per2

open Set Filter Topology ReactionDiffusionLib.LamLou.Internal.Ch02Evol
  ReactionDiffusionLib.LamLou.Internal.Ch02Eig

/-- **Powers of a complex eigenpair.** If `A x = Re z x − Im z y` and `A y = Im z x + Re z y`,
then the same holds for `A^n` and `z^n`. -/
theorem pow_eigenpair {M : Type*} [AddCommGroup M] [TopologicalSpace M] [Module ℝ M]
    (A : M →L[ℝ] M) {x y : M}
    {z : ℂ} (hx : A x = z.re • x - z.im • y) (hy : A y = z.im • x + z.re • y) (n : ℕ) :
    (A ^ n) x = (z ^ n).re • x - (z ^ n).im • y ∧
      (A ^ n) y = (z ^ n).im • x + (z ^ n).re • y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih.1, ih.2, pow_succ]
    simp only [map_sub, map_add, map_smul, hx, hy, Complex.mul_re, Complex.mul_im, smul_sub,
      smul_add, smul_smul]
    constructor
    · rw [sub_smul, add_smul]; abel
    · rw [add_smul, sub_smul]; abel

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {E : Submodule ℝ C(S, ℝ)}

/-- Iterates of a positive operator on `X` are positive. -/
theorem pow_nonneg_of_nonneg (P : absSpace E →L[ℝ] absSpace E)
    (hnn : ∀ y : absSpace E, (∀ s, 0 ≤ (y : C(S, ℝ)) s) → ∀ s, 0 ≤ (P y : C(S, ℝ)) s) (n : ℕ)
    (y : absSpace E) (hy : ∀ s, 0 ≤ (y : C(S, ℝ)) s) : ∀ s, 0 ≤ ((P ^ n) y : C(S, ℝ)) s := by
  induction n generalizing y with
  | zero => simpa using hy
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp]
    exact ih _ (hnn y hy)

/-- **Strong positivity on the closure from liftable minorants.** -/
theorem strongPos_closure (P : absSpace E →L[ℝ] absSpace E)
    (hnn : ∀ y : absSpace E, (∀ s, 0 ≤ (y : C(S, ℝ)) s) → ∀ s, 0 ≤ (P y : C(S, ℝ)) s) (n : ℕ)
    (hbump : ∀ y : absSpace E, (∀ s, 0 ≤ (y : C(S, ℝ)) s) → (∃ s, (y : C(S, ℝ)) s ≠ 0) →
      ∃ v : E, (∀ s, 0 ≤ (v : C(S, ℝ)) s ∧ (v : C(S, ℝ)) s ≤ (y : C(S, ℝ)) s) ∧
        ∃ s, (v : C(S, ℝ)) s ≠ 0)
    (hstr : ∀ v : E, (∀ s, 0 ≤ (v : C(S, ℝ)) s) → (∃ s, (v : C(S, ℝ)) s ≠ 0) →
      ∀ s, 0 < ((P ^ n) (absIncl E v) : C(S, ℝ)) s)
    (y : absSpace E) (hy : ∀ s, 0 ≤ (y : C(S, ℝ)) s) (hne : ∃ s, (y : C(S, ℝ)) s ≠ 0) :
    ∀ s, 0 < ((P ^ n) y : C(S, ℝ)) s := by
  obtain ⟨v, hv, hvne⟩ := hbump y hy hne
  intro s
  have h1 := hstr v (fun s => (hv s).1) hvne s
  have h2 := pow_nonneg_of_nonneg P hnn n (y - absIncl E v) (fun s => by
    simp only [Submodule.coe_sub, coe_absIncl, ContinuousMap.sub_apply]
    linarith [(hv s).2]) s
  rw [map_sub, Submodule.coe_sub, ContinuousMap.sub_apply] at h2
  linarith

/-- Bernoulli: `|z|^n < ρ^n − ε₀` for all relevant `z` gives a uniform `|z| ≤ ρ − ε`. -/
theorem exists_le_sub_of_pow_lt {ρ ε₀ : ℝ} (hρ : 0 < ρ) (hε₀ : 0 < ε₀) {n : ℕ} (hn : 1 ≤ n) :
    ∃ ε > 0, ∀ x : ℝ, 0 ≤ x → x ^ n < ρ ^ n - ε₀ → x ≤ ρ - ε := by
  set D : ℝ := n * ρ ^ (n - 1) with hD
  have hD0 : 0 < D := by positivity
  refine ⟨min (ρ / 2) (ε₀ / D), lt_min (by linarith) (by positivity), fun x hx hlt => ?_⟩
  by_contra hcon
  push Not at hcon
  set δ := min (ρ / 2) (ε₀ / D) with hδ
  have hδρ : δ ≤ ρ / 2 := min_le_left _ _
  have hδD : δ * D ≤ ε₀ := by
    have := min_le_right (ρ / 2) (ε₀ / D)
    rw [← hδ] at this
    calc δ * D ≤ ε₀ / D * D := mul_le_mul_of_nonneg_right this hD0.le
      _ = ε₀ := div_mul_cancel₀ _ hD0.ne'
  have hδ0 : 0 ≤ δ := le_min (by linarith) (by positivity)
  have h1 : (ρ - δ) ^ n ≤ x ^ n := pow_le_pow_left₀ (by linarith) hcon.le n
  have h2 : 1 + (n : ℝ) * (-δ / ρ) ≤ (1 + -δ / ρ) ^ n :=
    one_add_mul_le_pow (by rw [neg_div]; linarith [div_le_div_of_nonneg_right hδρ hρ.le,
      (by field_simp : ρ / 2 / ρ = 1 / 2)]) n
  have h3 : (ρ - δ) ^ n = ρ ^ n * (1 + -δ / ρ) ^ n := by
    rw [← mul_pow]; congr 1; field_simp; ring
  have h4 : ρ ^ n * (1 + (n : ℝ) * (-δ / ρ)) = ρ ^ n - δ * D := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    simp only [hD, Nat.add_sub_cancel, pow_succ]
    field_simp
    push_cast
    ring
  have h5 : ρ ^ n - δ * D ≤ (ρ - δ) ^ n := by
    rw [h3, ← h4]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
  linarith

/-- **Geometric simplicity and uniform gap through a strongly positive power.** See the module
docstring. -/
theorem exists_gap_of_pow (P : absSpace E →L[ℝ] absSpace E) (hP : IsCompactOperator P)
    {n : ℕ} (hn : 1 ≤ n)
    (hstr : ∀ y : absSpace E, (∀ s, 0 ≤ (y : C(S, ℝ)) s) → (∃ s, (y : C(S, ℝ)) s ≠ 0) →
      ∀ s, 0 < ((P ^ n) y : C(S, ℝ)) s)
    {ρ : ℝ} (hρ : 0 < ρ) {w : absSpace E} (hw : ∀ s, 0 < (w : C(S, ℝ)) s) (hPw : P w = ρ • w) :
    (∀ v : absSpace E, P v = ρ • v → ∃ κ : ℝ, v = κ • w) ∧
      ∃ ε > 0, ∀ z : ℂ,
        (∃ x y : absSpace E, (x ≠ 0 ∨ y ≠ 0) ∧
          P x = z.re • x - z.im • y ∧ P y = z.im • x + z.re • y) →
        z ≠ (ρ : ℂ) → ‖z‖ ≤ ρ - ε := by
  rcases isEmpty_or_nonempty S with hS | ⟨⟨s₀⟩⟩
  · -- `X = 0`: no eigenpairs
    have h0 : ∀ v : absSpace E, v = 0 := fun v =>
      Subtype.ext (ContinuousMap.ext fun s => isEmptyElim s)
    refine ⟨fun v _ => ⟨0, by rw [h0 v, zero_smul]⟩, 1, one_pos, fun z ⟨x, y, hxy, _⟩ _ => ?_⟩
    rcases hxy with h | h
    · exact absurd (h0 x) h
    · exact absurd (h0 y) h
  have : Nonempty S := ⟨s₀⟩
  set Q := P ^ n with hQ
  have hQc : IsCompactOperator Q := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : ⇑(P ^ (m + 1)) = ⇑(P ^ m) ∘ ⇑P := by rw [pow_succ]; rfl
    rw [hQ, e]
    exact hP.clm_comp _
  -- `Q` on eigenpairs of `P`
  have hpowE : ∀ (x y : absSpace E) (z : ℂ), P x = z.re • x - z.im • y →
      P y = z.im • x + z.re • y →
      Q x = (z ^ n).re • x - (z ^ n).im • y ∧ Q y = (z ^ n).im • x + (z ^ n).re • y := by
    intro x y z hx hy
    exact pow_eigenpair P hx hy n
  have hQw : Q w = (ρ ^ n) • w := by
    have h := (hpowE w 0 (ρ : ℂ) (by simp [hPw]) (by simp)).1
    rw [h]; simp [← Complex.ofReal_pow]
  have hwne : ∃ s, (w : C(S, ℝ)) s ≠ 0 := ⟨s₀, (hw s₀).ne'⟩
  obtain ⟨r, hr, ⟨u, hu, hQu, huniq⟩, ε₀, hε₀, hgap⟩ :=
    exists_pos_eigen Q hQc hstr ⟨w, fun s => (hw s).le, hwne⟩
  have hw0 : w ≠ 0 := fun h => by
    obtain ⟨s, hs⟩ := hwne; exact hs (by rw [h]; rfl)
  obtain ⟨hrρ, cw, hcw, hwu⟩ := huniq (ρ ^ n) w (fun s => (hw s).le) hw0 hQw
  -- geometric simplicity of `Q`
  obtain ⟨m₀, hm₀, hm₀w⟩ : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ s, m₀ ≤ (w : C(S, ℝ)) s := by
    obtain ⟨s₁, -, hs₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (w : C(S, ℝ)).continuous.continuousOn
    exact ⟨_, hw s₁, fun s => hs₁ (mem_univ s)⟩
  have hgeoQ : ∀ v : absSpace E, Q v = (ρ ^ n) • v → ∃ κ : ℝ, v = κ • w := by
    intro v hv
    set t : ℝ := ‖v‖ / m₀ + 1 with ht
    have hpos : ∀ s, 0 < ((v + t • w : absSpace E) : C(S, ℝ)) s := by
      intro s
      have h1 : |(v : C(S, ℝ)) s| ≤ ‖v‖ := norm_le_of_absSpace v s
      have h2 : ‖v‖ < t * m₀ := by
        rw [ht, add_mul, div_mul_cancel₀ _ hm₀.ne']; linarith
      simp only [Submodule.coe_add, Submodule.coe_smul, ContinuousMap.add_apply,
        ContinuousMap.smul_apply, smul_eq_mul]
      have h3 : t * m₀ ≤ t * (w : C(S, ℝ)) s :=
        mul_le_mul_of_nonneg_left (hm₀w s) (by positivity)
      linarith [neg_abs_le ((v : C(S, ℝ)) s)]
    have hne0 : v + t • w ≠ 0 := fun h => by
      have := hpos s₀; rw [h] at this; exact lt_irrefl _ this
    obtain ⟨-, c, -, hc⟩ := huniq (ρ ^ n) (v + t • w) (fun s => (hpos s).le) hne0
      (by rw [map_add, map_smul, hv, hQw, smul_add, smul_comm])
    refine ⟨c / cw - t, ?_⟩
    have e : v = (v + t • w) - t • w := by abel
    rw [e, hc, hwu]
    simp only [smul_smul]
    rw [sub_mul, div_mul_cancel₀ c hcw.ne', sub_smul]
  refine ⟨fun v hv => hgeoQ v ?_, ?_⟩
  · have h := (hpowE v 0 (ρ : ℂ) (by simp [hv]) (by simp)).1
    rw [h]; simp [← Complex.ofReal_pow]
  obtain ⟨ε, hε, hεb⟩ := exists_le_sub_of_pow_lt hρ hε₀ hn
  refine ⟨ε, hε, fun z ⟨x, y, hxy, hx, hy⟩ hzρ => hεb _ (norm_nonneg _) ?_⟩
  obtain ⟨hQx, hQy⟩ := hpowE x y z hx hy
  by_cases hzn : z ^ n = (r : ℂ)
  · exfalso
    have hre : (z ^ n).re = ρ ^ n := by rw [hzn, Complex.ofReal_re, hrρ]
    have him : (z ^ n).im = 0 := by rw [hzn, Complex.ofReal_im]
    obtain ⟨α, hα⟩ := hgeoQ x (by rw [hQx, hre, him, zero_smul, sub_zero])
    obtain ⟨β, hβ⟩ := hgeoQ y (by rw [hQy, hre, him, zero_smul, zero_add])
    have hws := hw s₀
    have ev : ∀ {v₁ v₂ : absSpace E}, v₁ = v₂ → (v₁ : C(S, ℝ)) s₀ = (v₂ : C(S, ℝ)) s₀ :=
      fun h => by rw [h]
    have f1 : α * ρ - (z.re * α - z.im * β) = 0 := by
      have := ev hx; rw [hα, hβ, map_smul, hPw] at this
      simp only [Submodule.coe_smul, Submodule.coe_sub, ContinuousMap.smul_apply,
        ContinuousMap.sub_apply, smul_eq_mul] at this
      have h2 : (α * ρ - (z.re * α - z.im * β)) * (w : C(S, ℝ)) s₀ = 0 := by
        linear_combination this
      exact (mul_eq_zero.1 h2).resolve_right hws.ne'
    have f2 : β * ρ - (z.im * α + z.re * β) = 0 := by
      have := ev hy; rw [hα, hβ, map_smul, hPw] at this
      simp only [Submodule.coe_smul, Submodule.coe_add, ContinuousMap.smul_apply,
        ContinuousMap.add_apply, smul_eq_mul] at this
      have h2 : (β * ρ - (z.im * α + z.re * β)) * (w : C(S, ℝ)) s₀ = 0 := by
        linear_combination this
      exact (mul_eq_zero.1 h2).resolve_right hws.ne'
    have hab : α ≠ 0 ∨ β ≠ 0 := by
      rcases hxy with h | h
      · exact Or.inl fun h0 => h (by rw [hα, h0, zero_smul])
      · exact Or.inr fun h0 => h (by rw [hβ, h0, zero_smul])
    have hpos : 0 < α ^ 2 + β ^ 2 := by
      rcases hab with h | h
      · have := sq_pos_of_ne_zero h; positivity
      · have := sq_pos_of_ne_zero h; positivity
    apply hzρ
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      have : (α ^ 2 + β ^ 2) * (ρ - z.re) = 0 := by linear_combination α * f1 + β * f2
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hpos.ne')).symm
    · simp only [Complex.ofReal_im]
      have : (α ^ 2 + β ^ 2) * z.im = 0 := by linear_combination β * f1 - α * f2
      exact (mul_eq_zero.1 this).resolve_left hpos.ne'
  · have h := hgap (z ^ n) ⟨x, y, hxy, hQx, hQy⟩ hzn
    rw [norm_pow] at h
    rw [hrρ]
    exact h

end ReactionDiffusionLib.LamLou.Internal.Ch03Per2

end
