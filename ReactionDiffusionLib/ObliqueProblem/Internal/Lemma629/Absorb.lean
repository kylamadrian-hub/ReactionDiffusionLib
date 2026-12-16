/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Lemma629.Assembly
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Holder

/-!
# Absorption for Gilbarg–Trudinger Lemma 6.29

The weighted Hölder bound `WHol Ω w u α Q` says that the `w`-weighted Hölder quotients
`min (w x) (w y)^{2+α} |D²u(x) - D²u(y)| / |x - y|^α` (coordinate entries, `w > 0`) are at most
`Q`. From the local estimate, `WHol Q` implies `WHol (B + Q / 2)` (`whol_step`); for
`w = d - ε` some `WHol Q₀` holds (`whol_fin`), hence `WHol (2 B)` (`whol_limit`). Letting
`ε = d_x / 2` gives (6.73) (`assembly`).

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.Lemma629.assembly`: (6.73) from `LocalEst`.
-/

public section

namespace ReactionDiffusionLib.ObliqueProblem.Lemma629

open Set Metric Filter Topology
open scoped NNReal

variable {m : ℕ}

/-- The `w`-weighted Hölder quotients of the coordinate second derivatives of `u` on
`{x ∈ Ω | 0 < w x}` are at most `Q`. -/
@[expose] def WHol (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (w u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (α : ℝ≥0) (Q : ℝ) : Prop :=
  ∀ x ∈ Ω, 0 < w x → ∀ y ∈ Ω, 0 < w y → ∀ i j,
    min (w x) (w y) ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j| ≤ Q * dist x y ^ (α : ℝ)

/-- A sequence of bounds `B + Q₀ / 2ⁿ` gives the bound `B`. -/
theorem le_of_forall_le_add_div_pow {V W B Q₀ : ℝ}
    (h : ∀ n : ℕ, V ≤ (B + Q₀ * (1 / 2) ^ n) * W) : V ≤ B * W := by
  have ht : Tendsto (fun n : ℕ ↦ (B + Q₀ * (1 / 2 : ℝ) ^ n) * W) atTop (𝓝 ((B + Q₀ * 0) * W)) :=
    ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul Q₀
      |>.const_add B).mul_const W
  rw [mul_zero, add_zero] at ht
  exact ge_of_tendsto' ht h

theorem WHol.mono {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {w u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {α : ℝ≥0} {Q Q' : ℝ} (h : WHol Ω w u α Q)
    (hQ : Q ≤ Q') : WHol Ω w u α Q' := fun x hx hwx y hy hwy i j ↦
  (h x hx hwx y hy hwy i j).trans (mul_le_mul_of_nonneg_right hQ (by positivity))

/-- **Iteration of the absorption step.** -/
theorem whol_limit {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {w u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {α : ℝ≥0} {B Q₀ : ℝ} (hQ₀ : 0 ≤ Q₀)
    (hB : 0 ≤ B) (h₀ : WHol Ω w u α Q₀)
    (hstep : ∀ Q, 0 ≤ Q → WHol Ω w u α Q → WHol Ω w u α (B + Q / 2)) :
    WHol Ω w u α (2 * B) := by
  have hn : ∀ n : ℕ, WHol Ω w u α (2 * B + Q₀ * (1 / 2) ^ n) := by
    intro n
    induction n with
    | zero => exact h₀.mono (by simp; linarith)
    | succ n ih =>
      refine (hstep _ (by positivity) ih).mono (le_of_eq ?_)
      rw [pow_succ]
      ring
  intro x hx hwx y hy hwy i j
  exact le_of_forall_le_add_div_pow fun n ↦ hn n x hx hwx y hy hwy i j

section Main

variable {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
  {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
  {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
  {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
  {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
  {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
  {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
  {M₀ Mφ Mf : ℝ} {α : ℝ≥0} {lam Lam κ : ℝ}

/-- The local estimate at a point, in terms of `L = 64 / μ`: `w x ≤ L R` and the bounds of
`local_step`. -/
theorem local_step' {ε₀ K r₀ μ : ℝ} (hloc : LocalEstAt m α lam Lam κ ε₀ K r₀) (hε₀ : 0 ≤ ε₀)
    (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμr : ∀ x ∈ Ω, μ * w x ≤ r₀) (hw : ∀ x y, w x - dist x y ≤ w y)
    (hfr : ∀ x ∈ Ω, ∀ z ∈ frontier Ω, dist x z < w x → z ∈ Lemma627.flatEmbed m '' T)
    {Q : ℝ} (hQ : 0 ≤ Q) (HQ : WHol Ω w u α Q)
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x ∈ Ω) (hwx : 0 < w x) :
    ∃ R : ℝ, 0 < R ∧ w x ≤ 64 / μ * R ∧ ∀ y ∈ Ω, w x ≤ 64 / μ * dist y x ∨ ∀ i j,
      R * |fderiv ℝ u y (EuclideanSpace.single i 1)| ≤
        K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ (2 + (α : ℝ)) * Q) ∧
      R ^ 2 * |d2 u y i j| ≤ K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ (2 + (α : ℝ)) * Q) ∧
      ∀ z ∈ Ω, dist z x < μ * w x / 64 → R ^ (2 + (α : ℝ)) * |d2 u y i j - d2 u z i j| ≤
        (K * (M₀ + Mφ + Mf) + ε₀ * (μ ^ (2 + (α : ℝ)) * Q)) * dist y z ^ (α : ℝ) := by
  obtain ⟨R, hR, H⟩ := local_step hloc hε₀ hH hμ0 hμ1 hμr hw hfr hQ HQ hx hwx
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  refine ⟨R, hR0, ?_, fun y hy ↦ ?_⟩
  · rw [div_mul_eq_mul_div, le_div_iff₀ hμ0]
    linarith
  · by_cases hyx : dist y x < μ * w x / 64
    · exact Or.inr (H y hy hyx)
    · refine Or.inl ?_
      push Not at hyx
      rw [div_mul_eq_mul_div, le_div_iff₀ hμ0]
      linarith

/-- **The absorption step.** -/
theorem whol_step {ε₀ K r₀ μ : ℝ} (hloc : LocalEstAt m α lam Lam κ ε₀ K r₀) (hε₀ : 0 ≤ ε₀)
    (hε₀' : 4 * 64 ^ 3 * ε₀ ≤ 1) (hK : 0 < K) (hα1 : α < 1)
    (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf)
    {w : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    (hμr : ∀ x ∈ Ω, μ * w x ≤ r₀) (hw : ∀ x y, w x - dist x y ≤ w y)
    (hfr : ∀ x ∈ Ω, ∀ z ∈ frontier Ω, dist x z < w x → z ∈ Lemma627.flatEmbed m '' T)
    {Q : ℝ} (hQ : 0 ≤ Q) (HQ : WHol Ω w u α Q) :
    WHol Ω w u α (2 * (64 / μ) ^ 3 * K * (M₀ + Mφ + Mf) + Q / 2) := by
  set L := 64 / μ with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hμ0]; linarith
  set A := M₀ + Mφ + Mf with hA
  have hA0 : 0 ≤ A := by have := hH.hM₀; have := hH.hMφ; have := hH.hMf; positivity
  set p : ℝ := 2 + (α : ℝ) with hp
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  have hp3 : p ≤ 3 := by linarith
  set Bnd := K * A + ε₀ * (μ ^ p * Q) with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  -- the bound on `w² |D²u|`
  have P2 : ∀ z ∈ Ω, 0 < w z → ∀ i j, w z ^ 2 * |d2 u z i j| ≤ L ^ 2 * Bnd := by
    intro z hz hwz i j
    obtain ⟨R, hR, hwR, H⟩ := local_step' hloc hε₀ hH hμ0 hμ1 hμr hw hfr hQ HQ hz hwz
    rcases H z hz with h | h
    · rw [dist_self, mul_zero] at h
      linarith
    have h2 := (h i j).2.1
    have hsq : w z ^ 2 ≤ L ^ 2 * R ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hwz.le hwR 2
    calc w z ^ 2 * |d2 u z i j| ≤ L ^ 2 * R ^ 2 * |d2 u z i j| :=
          mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
      _ = L ^ 2 * (R ^ 2 * |d2 u z i j|) := by ring
      _ ≤ L ^ 2 * Bnd := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hLp : L ^ p ≤ L ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 hp3
  have hL3 : L ^ (3 : ℝ) = L ^ 3 := by norm_num
  have h64 : (64 : ℝ) ^ p ≤ 64 ^ 3 := by
    have := Real.rpow_le_rpow_of_exponent_le (x := (64 : ℝ)) (by norm_num) hp3
    norm_num at this ⊢
    exact this
  have hLμ : L ^ p * μ ^ p = 64 ^ p := by
    rw [← Real.mul_rpow (by positivity) hμ0.le, hL, div_mul_cancel₀ _ hμ0.ne']
  have hfinal : 2 * L ^ p * Bnd ≤ 2 * L ^ 3 * K * A + Q / 2 := by
    have e : 2 * L ^ p * Bnd = 2 * L ^ p * K * A + 2 * (L ^ p * μ ^ p) * ε₀ * Q := by
      rw [hBnd]; ring
    rw [e, hLμ]
    have h1 : 2 * L ^ p * K * A ≤ 2 * L ^ 3 * K * A := by
      have := hLp.trans_eq hL3
      have hKA : 0 ≤ K * A := by positivity
      have := mul_le_mul_of_nonneg_right this hKA
      linarith
    have h2 : 2 * (64 : ℝ) ^ p * ε₀ * Q ≤ Q / 2 := by
      have h3 : 2 * (64 : ℝ) ^ p * ε₀ ≤ 1 / 2 := by nlinarith
      nlinarith
    linarith
  intro x hx hwx y hy hwy i j
  wlog hxy : w x ≤ w y generalizing x y
  · have := this y hy hwy x hx hwx (le_of_not_ge hxy)
    rwa [min_comm, abs_sub_comm, dist_comm] at this
  rw [min_eq_left hxy]
  have hd := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)
  have hab := abs_nonneg (d2 u x i j - d2 u y i j)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hfinal hd)
  obtain ⟨R, hR, hwR, H⟩ := local_step' hloc hε₀ hH hμ0 hμ1 hμr hw hfr hQ HQ hx hwx
  have hsplit : w x ^ p = w x ^ 2 * w x ^ (α : ℝ) := by
    rw [hp, Real.rpow_add hwx, Real.rpow_two]
  rcases H x hx with h | h
  · rw [dist_self, mul_zero] at h
    linarith
  by_cases hnear : dist y x < μ * w x / 64
  · -- both points in the half-ball at `x`
    have h3 := (h i j).2.2 y hy hnear
    have hpow : w x ^ p ≤ L ^ p * R ^ p := by
      rw [← Real.mul_rpow (by positivity) hR.le]
      exact Real.rpow_le_rpow hwx.le hwR (by positivity)
    calc w x ^ p * |d2 u x i j - d2 u y i j|
        ≤ L ^ p * R ^ p * |d2 u x i j - d2 u y i j| := mul_le_mul_of_nonneg_right hpow hab
      _ = L ^ p * (R ^ p * |d2 u x i j - d2 u y i j|) := by ring
      _ ≤ L ^ p * (Bnd * dist x y ^ (α : ℝ)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 2 * L ^ p * Bnd * dist x y ^ (α : ℝ) := by
          have := mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ L) p) hBnd0) hd
          linarith
  · -- far apart: use the bounds on `D²u` at both points
    push Not at hnear
    have hfar : w x ≤ L * dist x y := by
      rw [dist_comm, hL, div_mul_eq_mul_div, le_div_iff₀ hμ0]
      linarith
    have htri := abs_sub (d2 u x i j) (d2 u y i j)
    have hy2 : w x ^ 2 * |d2 u y i j| ≤ L ^ 2 * Bnd :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hwx.le hxy 2) (abs_nonneg _)).trans
        (P2 y hy hwy i j)
    have hsum : w x ^ 2 * |d2 u x i j - d2 u y i j| ≤ 2 * (L ^ 2 * Bnd) := by
      nlinarith [mul_le_mul_of_nonneg_left htri (sq_nonneg (w x)), P2 x hx hwx i j]
    have hwa : w x ^ (α : ℝ) ≤ L ^ (α : ℝ) * dist x y ^ (α : ℝ) := by
      rw [← Real.mul_rpow (by positivity) dist_nonneg]
      exact Real.rpow_le_rpow hwx.le hfar (by positivity)
    have hLsplit : L ^ p = L ^ 2 * L ^ (α : ℝ) := by
      rw [hp, Real.rpow_add (by positivity), Real.rpow_two]
    rw [hsplit, hLsplit]
    calc w x ^ 2 * w x ^ (α : ℝ) * |d2 u x i j - d2 u y i j|
        = w x ^ (α : ℝ) * (w x ^ 2 * |d2 u x i j - d2 u y i j|) := by ring
      _ ≤ (L ^ (α : ℝ) * dist x y ^ (α : ℝ)) * (2 * (L ^ 2 * Bnd)) :=
          mul_le_mul hwa hsum (by positivity) (by positivity)
      _ = 2 * (L ^ 2 * L ^ (α : ℝ)) * Bnd * dist x y ^ (α : ℝ) := by ring

/-- For `w = d - ε` (`d_x = dist (x, ∂Ω - T)`, `ε > 0`), some weighted Hölder bound holds: the
set `{w > 0}` has compact closure in `Ω ∪ T`. -/
theorem whol_fin (hα1 : α < 1) (hH : Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf) {D ε : ℝ}
    (hD : 1 ≤ D)
    (hε : 0 < ε)
    (hδD : ∀ x ∈ Ω, infDist x (frontier Ω \ Lemma627.flatEmbed m '' T) ≤ D) :
    ∃ Q₀ : ℝ, 0 ≤ Q₀ ∧
      WHol Ω (fun x ↦ infDist x (frontier Ω \ Lemma627.flatEmbed m '' T) - ε) u α Q₀ := by
  set S := frontier Ω \ Lemma627.flatEmbed m '' T with hS
  set K₀ := closure {x ∈ Ω | ε < infDist x S} with hK₀
  have hsub : K₀ ⊆ Ω ∪ Lemma627.flatEmbed m '' T := by
    intro z hz
    have hcl : z ∈ closure Ω := closure_mono (sep_subset Ω _) hz
    have hle : ε ≤ infDist z S := by
      have hc : IsClosed {x | ε ≤ infDist x S} :=
        isClosed_le continuous_const (continuous_infDist_pt S)
      exact (closure_minimal (fun x (hx : x ∈ {x ∈ Ω | ε < infDist x S}) ↦ le_of_lt hx.2) hc) hz
    by_cases hzΩ : z ∈ Ω
    · exact Or.inl hzΩ
    by_cases hzT : z ∈ Lemma627.flatEmbed m '' T
    · exact Or.inr hzT
    exfalso
    have hfr : z ∈ frontier Ω := by rw [hH.isOpen.frontier_eq]; exact ⟨hcl, hzΩ⟩
    have := infDist_zero_of_mem (show z ∈ S from ⟨hfr, hzT⟩)
    linarith
  have hcpt : IsCompact K₀ :=
    isCompact_of_isClosed_isBounded isClosed_closure
      (hH.isBounded.subset (sep_subset Ω _)).closure
  obtain ⟨Ku, hKu⟩ := hH.hD2 K₀ hsub hcpt
  refine ⟨D ^ 3 * Ku, by positivity, fun x hx hwx y hy hwy i j ↦ ?_⟩
  simp only at hwx hwy
  have hxK : x ∈ K₀ ∩ Ω := ⟨subset_closure ⟨hx, by linarith⟩, hx⟩
  have hyK : y ∈ K₀ ∩ Ω := ⟨subset_closure ⟨hy, by linarith⟩, hy⟩
  have h1 : |d2 u x i j - d2 u y i j| ≤ Ku * dist x y ^ (α : ℝ) := by
    have := hKu.dist_le hxK hyK
    rw [dist_eq_norm] at this
    refine le_trans ?_ this
    have := abs_apply_single_le (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y) i j
    simpa using this
  have hmin0 : 0 < min (infDist x S - ε) (infDist y S - ε) := lt_min hwx hwy
  have hminD : min (infDist x S - ε) (infDist y S - ε) ≤ D :=
    (min_le_left _ _).trans (by linarith [hδD x hx])
  have hp : min (infDist x S - ε) (infDist y S - ε) ^ (2 + (α : ℝ)) ≤ D ^ 3 := by
    calc min (infDist x S - ε) (infDist y S - ε) ^ (2 + (α : ℝ)) ≤ D ^ (2 + (α : ℝ)) :=
          Real.rpow_le_rpow hmin0.le hminD (by positivity)
      _ ≤ D ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hD (by
          have : (α : ℝ) < 1 := by exact_mod_cast hα1
          linarith)
      _ = D ^ 3 := by norm_num
  calc min (infDist x S - ε) (infDist y S - ε) ^ (2 + (α : ℝ)) * |d2 u x i j - d2 u y i j|
      ≤ D ^ 3 * (Ku * dist x y ^ (α : ℝ)) :=
        mul_le_mul hp h1 (abs_nonneg _) (by positivity)
    _ = D ^ 3 * Ku * dist x y ^ (α : ℝ) := by ring

end Main

/-- **(6.73) from the local estimate** (GT Lemma 6.29 given `LocalEst`), in the form of the
conclusion of `gt_lemma_6_29`. -/
theorem assembly {α : ℝ≥0} {lam Lam κ : ℝ} (hL : LocalEst m α lam Lam κ) (hα1 : α < 1)
    (d : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
        {b : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))}
        {c u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
        {β : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))}
        {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
        {M₀ Mφ Mf : ℝ}, Hyp α lam Lam κ Ω T a b c u β γ φ Du M₀ Mφ Mf → diam Ω = d →
        (∀ i, ∀ x ∈ Ω, infDist x (frontier Ω \ Lemma627.flatEmbed m '' T) *
            |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ C * (M₀ + Mφ + Mf)) ∧
        ∀ i j,
          (∀ x ∈ Ω, infDist x (frontier Ω \ Lemma627.flatEmbed m '' T) ^ 2 * |d2 u x i j| ≤
            C * (M₀ + Mφ + Mf)) ∧
          ∀ x ∈ Ω, ∀ y ∈ Ω,
            min (infDist x (frontier Ω \ Lemma627.flatEmbed m '' T))
                (infDist y (frontier Ω \ Lemma627.flatEmbed m '' T)) ^ (2 + (α : ℝ)) *
              |d2 u x i j - d2 u y i j| ≤ C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨K, r₀, hK, hr₀, -, hloc⟩ := hL (1 / 2 ^ 20) (by positivity)
  have hε₀ : (0 : ℝ) ≤ 1 / 2 ^ 20 := by positivity
  have hε₀' : 4 * 64 ^ 3 * (1 / 2 ^ 20 : ℝ) ≤ 1 := by norm_num
  set D : ℝ := 1 + |d| with hD
  have hD1 : 1 ≤ D := by have := abs_nonneg d; linarith
  have hD0 : 0 < D := by linarith
  set μ : ℝ := min 1 (r₀ / D) with hμ
  have hμ0 : 0 < μ := lt_min one_pos (div_pos hr₀ hD0)
  have hμ1 : μ ≤ 1 := min_le_left _ _
  have hμD : μ * D ≤ r₀ := by
    have := min_le_right 1 (r₀ / D)
    rw [← hμ, le_div_iff₀ hD0] at this
    exact this
  set L : ℝ := 64 / μ with hL
  have hL1 : 1 ≤ L := by rw [hL, le_div_iff₀ hμ0]; linarith
  have hL0 : 0 < L := by linarith
  refine ⟨64 * L ^ 5 * K, by positivity, ?_⟩
  intro Ω T a b c u β γ φ Du M₀ Mφ Mf hH hdiam
  set S := frontier Ω \ Lemma627.flatEmbed m '' T with hS
  set A := M₀ + Mφ + Mf with hA
  have hA0 : 0 ≤ A := by have := hH.hM₀; have := hH.hMφ; have := hH.hMf; positivity
  have hδ0 : ∀ x, 0 ≤ infDist x S := fun x ↦ infDist_nonneg
  have hδD : ∀ x ∈ Ω, infDist x S ≤ D := by
    intro x hx
    rcases S.eq_empty_or_nonempty with he | ⟨z, hz⟩
    · rw [he, infDist_empty]
      linarith
    · refine (infDist_le_dist_of_mem hz).trans ?_
      have h1 : dist x z ≤ diam (closure Ω) :=
        dist_le_diam_of_mem hH.isBounded.closure (subset_closure hx) (frontier_subset_closure hz.1)
      rw [diam_closure, hdiam] at h1
      have := le_abs_self d
      linarith
  set p : ℝ := 2 + (α : ℝ) with hp
  have hμp : μ ^ p ≤ 1 := Real.rpow_le_one hμ0.le hμ1 (by positivity)
  set B₀ := 2 * L ^ 3 * K * A with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  -- the weighted Hölder bound for `w = d - ε`, uniformly in `ε`
  have key : ∀ ε : ℝ, 0 < ε → WHol Ω (fun x ↦ infDist x S - ε) u α (2 * B₀) := by
    intro ε hε
    obtain ⟨Q₀, hQ₀, h₀⟩ := whol_fin hα1 hH hD1 hε hδD
    have hμr : ∀ x ∈ Ω, μ * (infDist x S - ε) ≤ r₀ := fun x hx ↦
      (mul_le_mul_of_nonneg_left (by linarith [hδD x hx]) hμ0.le).trans hμD
    have hw : ∀ x y, (infDist x S - ε) - dist x y ≤ infDist y S - ε := fun x y ↦ by
      have := infDist_le_infDist_add_dist (x := x) (y := y) (s := S)
      linarith
    have hfr : ∀ x ∈ Ω, ∀ z ∈ frontier Ω, dist x z < infDist x S - ε →
        z ∈ Lemma627.flatEmbed m '' T := by
      intro x _ z hz hzx
      by_contra hn
      have := infDist_le_dist_of_mem (x := x) (show z ∈ S from ⟨hz, hn⟩)
      linarith
    refine whol_limit hQ₀ hB₀0 h₀ fun Q hQ HQ ↦ ?_
    exact whol_step hloc hε₀ hε₀' hK hα1 hH hμ0 hμ1 hμr hw hfr hQ HQ
  -- the local estimate at `x`, with `ε = d_x / 2`
  have hBig : K * A + 1 / 2 ^ 20 * (μ ^ p * (2 * B₀)) ≤ 5 * L ^ 3 * K * A := by
    have hL3 : 1 ≤ L ^ 3 := one_le_pow₀ hL1
    have h1 : 1 / 2 ^ 20 * (μ ^ p * (2 * B₀)) ≤ 2 * B₀ := by
      have : 1 / 2 ^ 20 * μ ^ p ≤ 1 :=
        calc 1 / 2 ^ 20 * μ ^ p ≤ 1 / 2 ^ 20 * 1 := mul_le_mul_of_nonneg_left hμp hε₀
          _ ≤ 1 := by norm_num
      have h2 := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * B₀)
      linarith
    have hKA : 0 ≤ K * A := by positivity
    have := mul_le_mul_of_nonneg_right hL3 hKA
    rw [hB₀] at h1
    nlinarith
  have hpt : ∀ x ∈ Ω, 0 < infDist x S → ∃ R : ℝ, 0 < R ∧ infDist x S ≤ 2 * L * R ∧ ∀ i j,
      R * |fderiv ℝ u x (EuclideanSpace.single i 1)| ≤ 5 * L ^ 3 * K * A ∧
      R ^ 2 * |d2 u x i j| ≤ 5 * L ^ 3 * K * A := by
    intro x hx hδx
    have hε : 0 < infDist x S / 2 := by positivity
    have hμr : ∀ x ∈ Ω, μ * (infDist x S - infDist x S / 2) ≤ r₀ := by
      intro z hz
      exact (mul_le_mul_of_nonneg_left (by linarith [hδD z hz, hδ0 x]) hμ0.le).trans hμD
    obtain ⟨R, hR, hwR, H⟩ := local_step' hloc hε₀ hH hμ0 hμ1
      (w := fun z ↦ infDist z S - infDist x S / 2)
      (fun z hz ↦ (mul_le_mul_of_nonneg_left (by linarith [hδD z hz]) hμ0.le).trans hμD)
      (fun z y ↦ by have := infDist_le_infDist_add_dist (x := z) (y := y) (s := S); linarith)
      (fun z _ z' hz' hzz' ↦ by
        by_contra hn
        have := infDist_le_dist_of_mem (x := z) (show z' ∈ S from ⟨hz', hn⟩)
        linarith)
      (by positivity) (key _ hε) hx (by linarith)
    rcases H x hx with h | h
    · rw [dist_self, mul_zero] at h
      linarith
    refine ⟨R, hR, by rw [← hL] at hwR; linarith, fun i j ↦ ⟨?_, ?_⟩⟩
    · exact ((h i j).1.trans_eq (by rw [← hp])).trans hBig
    · exact ((h i j).2.1.trans_eq (by rw [← hp])).trans hBig
  have hL5 : L ^ 4 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hL35 : L ^ 3 ≤ L ^ 5 := pow_le_pow_right₀ hL1 (by norm_num)
  have hKA : 0 ≤ K * A := by positivity
  refine ⟨fun i x hx ↦ ?_, fun i j ↦ ⟨fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩⟩
  · rcases (hδ0 x).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]
      positivity
    obtain ⟨R, hR, hδR, hb⟩ := hpt x hx hpos
    have h1 := (hb i i).1
    have hab := abs_nonneg (fderiv ℝ u x (EuclideanSpace.single i 1))
    calc infDist x S * |fderiv ℝ u x (EuclideanSpace.single i 1)|
        ≤ 2 * L * R * |fderiv ℝ u x (EuclideanSpace.single i 1)| :=
          mul_le_mul_of_nonneg_right hδR hab
      _ = 2 * L * (R * |fderiv ℝ u x (EuclideanSpace.single i 1)|) := by ring
      _ ≤ 2 * L * (5 * L ^ 3 * K * A) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 10 * (L ^ 4 * (K * A)) := by ring
      _ ≤ 64 * (L ^ 5 * (K * A)) := by nlinarith [mul_le_mul_of_nonneg_right hL5 hKA]
      _ = 64 * L ^ 5 * K * A := by ring
  · rcases (hδ0 x).eq_or_lt with h0 | hpos
    · rw [← h0]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
      positivity
    obtain ⟨R, hR, hδR, hb⟩ := hpt x hx hpos
    have h2 := (hb i j).2
    have hab := abs_nonneg (d2 u x i j)
    have hsq : infDist x S ^ 2 ≤ (2 * L * R) ^ 2 := pow_le_pow_left₀ (hδ0 x) hδR 2
    calc infDist x S ^ 2 * |d2 u x i j| ≤ (2 * L * R) ^ 2 * |d2 u x i j| :=
          mul_le_mul_of_nonneg_right hsq hab
      _ = 4 * L ^ 2 * (R ^ 2 * |d2 u x i j|) := by ring
      _ ≤ 4 * L ^ 2 * (5 * L ^ 3 * K * A) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 20 * (L ^ 5 * (K * A)) := by ring
      _ ≤ 64 * (L ^ 5 * (K * A)) := by nlinarith [mul_nonneg (pow_nonneg hL0.le 5) hKA]
      _ = 64 * L ^ 5 * K * A := by ring
  · have hd := Real.rpow_nonneg (dist_nonneg (x := x) (y := y)) (α : ℝ)
    set m₀ := min (infDist x S) (infDist y S) with hm₀
    have hm0 : 0 ≤ m₀ := le_min (hδ0 x) (hδ0 y)
    rcases hm0.eq_or_lt with h0 | hpos
    · rw [← h0, Real.zero_rpow (by positivity), zero_mul]
      positivity
    have hε : 0 < m₀ / 2 := by positivity
    have hxw : 0 < infDist x S - m₀ / 2 := by linarith [min_le_left (infDist x S) (infDist y S)]
    have hyw : 0 < infDist y S - m₀ / 2 := by
      linarith [min_le_right (infDist x S) (infDist y S)]
    have h := key _ hε x hx hxw y hy hyw i j
    rw [min_sub_sub_right, ← hm₀, show m₀ - m₀ / 2 = m₀ / 2 by ring] at h
    have hpow : m₀ ^ p ≤ 8 * (m₀ / 2) ^ p := by
      have e : m₀ ^ p = 2 ^ p * (m₀ / 2) ^ p := by
        rw [← Real.mul_rpow (by norm_num) hε.le]; ring_nf
      rw [e]
      have : (2 : ℝ) ^ p ≤ 8 := by
        calc (2 : ℝ) ^ p ≤ 2 ^ (3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by
              have : (α : ℝ) < 1 := by exact_mod_cast hα1
              linarith)
          _ = 8 := by norm_num
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hab := abs_nonneg (d2 u x i j - d2 u y i j)
    calc m₀ ^ p * |d2 u x i j - d2 u y i j| ≤ 8 * (m₀ / 2) ^ p * |d2 u x i j - d2 u y i j| :=
          mul_le_mul_of_nonneg_right hpow hab
      _ = 8 * ((m₀ / 2) ^ p * |d2 u x i j - d2 u y i j|) := by ring
      _ ≤ 8 * (2 * B₀ * dist x y ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h (by norm_num)
      _ = 32 * (L ^ 3 * (K * A)) * dist x y ^ (α : ℝ) := by rw [hB₀]; ring
      _ ≤ 64 * (L ^ 5 * (K * A)) * dist x y ^ (α : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ hd
          nlinarith [mul_le_mul_of_nonneg_right hL35 hKA, mul_nonneg (pow_nonneg hL0.le 3) hKA]
      _ = 64 * L ^ 5 * K * A * dist x y ^ (α : ℝ) := by ring

end ReactionDiffusionLib.ObliqueProblem.Lemma629

end
