/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.TouchingLocal
public import ReactionDiffusionLib.Viscosity.IsTimeMeasurableHJSupersolution
public import Mathlib.Analysis.InnerProductSpace.PiL2
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DistributionalIntegrated
import ReactionDiffusionLib.Papers.CalvezLam.Internal.DominatingFunction
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-!
# Supersolutions in the sense of Definition 13 and continuous lower bounds of `I`

Calvez–Lam (arXiv:1809.05317v1), proof of Proposition 14 (p. 20), for Lipschitz `I_k ≤ I`: "It
follows from (H2) and (A.5) that `u` is also a super-solution associated with `I_k(t)`." Here:
for a continuous `Î ≤ I`, a supersolution in the sense of Definition 13 for `I` is a viscosity
supersolution for `Î` in the usual sense (test functions touching from below). (The module name
refers to Remark 4 of the journal version of the paper, which states this step.)

* `exists_isLeast_of_confined`: the minimum `m(t)` of `w(t, ·)` over `ℝᵈ` when the sublevel set
  `{w(t, ·) ≤ w(t, x₀)}` is confined near `x₀`: existence, location of the minimisers, and
  continuity in `t`;
* `isNonautEvolutiveHJSupersolutionOn_of_isTimeMeasurableHJSupersolution`: the step. The test
  function of Definition 13 is `ψ(y) = φ(t₀, y) − |y − x₀|² − χ(y)` (`φ(t₀, ·)` extended to a
  global `C¹` function, `χ` a `C¹` function dominating `u` far away); the inequality
  `m′ + S ≥ 0` is integrated over `[t₀ − h/2, t₀]`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Filter Set Topology Metric InnerProductSpace TauCeti.PDE
  ReactionDiffusionLib.Viscosity

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- **Minimum over `ℝᵈ` of a function confined near `x₀`.** If, for `t ∈ (a, b)`, `w(t, ·)` is
continuous on `B̄(x₀, r)`, exceeds `w(t, x₀)` outside this ball, and
`w(t, y) ≤ w(t, x₀)` forces `|y − x₀| ≤ ρ` inside it, and if `t ↦ w(t, y)` is `Λ`-Lipschitz for
`y` in the ball, then the minimum `m(t)` of `w(t, ·)` is attained, its minimisers lie in
`B̄(x₀, ρ)`, `m ≤ w(·, x₀)`, and `m` is continuous on `(a, b)`. -/
theorem exists_isLeast_of_confined {w : ℝ → 𝔼 → ℝ} {x₀ : 𝔼} {a b r ρ Λ : ℝ} (hr : 0 ≤ r)
    (hΛ : 0 ≤ Λ) (hcont : ∀ t ∈ Ioo a b, ContinuousOn (w t) (closedBall x₀ r))
    (hout : ∀ t ∈ Ioo a b, ∀ y, r < ‖y - x₀‖ → w t x₀ < w t y)
    (hconf : ∀ t ∈ Ioo a b, ∀ y, ‖y - x₀‖ ≤ r → w t y ≤ w t x₀ → ‖y - x₀‖ ≤ ρ)
    (hlip : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, ∀ y, ‖y - x₀‖ ≤ r → |w t y - w s y| ≤ Λ * |t - s|) :
    ∃ m : ℝ → ℝ, (∀ t ∈ Ioo a b, IsLeast (range (w t)) (m t)) ∧
      (∀ t ∈ Ioo a b, ∀ y, w t y = m t → ‖y - x₀‖ ≤ ρ) ∧ (∀ t ∈ Ioo a b, m t ≤ w t x₀) ∧
      ContinuousOn m (Ioo a b) := by
  have hx₀ : x₀ ∈ closedBall x₀ r := mem_closedBall_self hr
  have hmin : ∀ t ∈ Ioo a b, ∃ y, ‖y - x₀‖ ≤ r ∧ ∀ z, w t y ≤ w t z := fun t ht ↦ by
    obtain ⟨y, hy, hymin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn ⟨x₀, hx₀⟩ (hcont t ht)
    refine ⟨y, by simpa [dist_eq_norm] using hy, fun z ↦ ?_⟩
    by_cases hz : ‖z - x₀‖ ≤ r
    · exact hymin (by simpa [dist_eq_norm] using hz)
    · exact (hymin hx₀).trans (hout t ht z (not_le.mp hz)).le
  set m : ℝ → ℝ := fun t ↦ sInf (range (w t)) with hm
  have hleast : ∀ t ∈ Ioo a b, IsLeast (range (w t)) (m t) := fun t ht ↦ by
    obtain ⟨y, -, hy⟩ := hmin t ht
    have h1 : IsLeast (range (w t)) (w t y) := ⟨mem_range_self y, by
      rintro _ ⟨z, rfl⟩
      exact hy z⟩
    rw [hm]
    simpa only [h1.csInf_eq] using h1
  have hle : ∀ t ∈ Ioo a b, m t ≤ w t x₀ := fun t ht ↦ (hleast t ht).2 (mem_range_self x₀)
  have hin : ∀ t ∈ Ioo a b, ∀ y, w t y = m t → ‖y - x₀‖ ≤ r := fun t ht y hy ↦ by
    by_contra hcon
    have := hout t ht y (not_le.mp hcon)
    linarith [hle t ht]
  refine ⟨m, hleast, fun t ht y hy ↦ hconf t ht y (hin t ht y hy) (hy ▸ hle t ht), hle, ?_⟩
  have key : ∀ t ∈ Ioo a b, ∀ s ∈ Ioo a b, m t ≤ m s + Λ * |t - s| := fun t ht s hs ↦ by
    obtain ⟨y, hy⟩ := (hleast s hs).1
    have h1 := (hleast t ht).2 (mem_range_self y)
    have h2 := hlip t ht s hs y (hin s hs y hy)
    linarith [le_abs_self (w t y - w s y)]
  have hL : LipschitzOnWith Λ.toNNReal m (Ioo a b) :=
    LipschitzOnWith.of_dist_le_mul fun t ht s hs ↦ by
      rw [Real.coe_toNNReal _ hΛ, Real.dist_eq, Real.dist_eq, abs_le]
      have h1 := key t ht s hs
      have h2 := key s hs t ht
      rw [abs_sub_comm] at h2
      constructor <;> linarith
  exact hL.continuousOn

/-- **Continuous lower bounds of `I`.** A locally Lipschitz supersolution in the sense of
Definition 13 for `I` is a viscosity supersolution in the usual sense for every continuous
`Î ≤ I` (a.e.), when `H` is non-increasing in `I`. -/
theorem isNonautEvolutiveHJSupersolutionOn_of_isTimeMeasurableHJSupersolution
    {H : ℝ → 𝔼 → 𝔼 → ℝ} {I Î : ℝ → ℝ} {T : ℝ} {u : ℝ → 𝔼 → ℝ}
    (hH : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ H z.1 z.2.1 z.2.2))
    (hHanti : ∀ x p, Antitone (fun i ↦ H i x p))
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (hsup : IsTimeMeasurableHJSupersolution (fun t x p ↦ H (I t) x p) T u)
    (hÎ : Continuous Î) (hle : ∀ᵐ t ∂volume.restrict (Ioo 0 T), Î t ≤ I t) :
    IsNonautEvolutiveHJSupersolutionOn (fun t x _ p ↦ H (Î t) x p) (Ioo 0 T) univ u := by
  rw [isNonautEvolutiveHJSupersolutionOn_iff]
  intro t₀ x₀ φ hφ htouch
  by_contra hneg
  rw [not_le] at hneg
  set q₀ := deriv (fun t ↦ φ t x₀) t₀ with hq₀
  set p₀ := gradient (φ t₀) x₀ with hp₀
  set H₀ := H (Î t₀) x₀ p₀ with hH₀
  set η : ℝ := -(q₀ + H₀) / 3 with hη
  have hηpos : 0 < η := by rw [hη]; linarith
  have heq : u t₀ x₀ = φ t₀ x₀ := (touchesEvoFromBelowOn_iff.mp htouch).2.2.1
  -- continuity of `H`, `Î`
  obtain ⟨ρH, hρH, hHc⟩ : ∃ ρH > 0, ∀ i y p, |i - Î t₀| < ρH → ‖y - x₀‖ < ρH →
      ‖p - p₀‖ < ρH → H i y p < H₀ + η := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp
      (hH.continuousAt (x := (Î t₀, x₀, p₀))) η hηpos
    refine ⟨δ, hδ, fun i y p hi hy hp ↦ ?_⟩
    have h1 := h (x := (i, y, p)) (by
      rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, dist_eq_norm, dist_eq_norm]
      exact max_lt hi (max_lt hy hp))
    rw [Real.dist_eq] at h1
    linarith [(abs_lt.mp h1).2]
  obtain ⟨hI, hhI, hÎc⟩ : ∃ hI > 0, ∀ t, |t - t₀| < hI → |Î t - Î t₀| < ρH := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hÎ.continuousAt (x := t₀)) ρH hρH
    exact ⟨δ, hδ, fun t ht ↦ by
      have := h (x := t) (by rwa [Real.dist_eq])
      rwa [Real.dist_eq] at this⟩
  -- local data of the test function
  obtain ⟨rA, hrA, hIcc, hloc⟩ := exists_radius_of_touchesEvoFromBelowOn hηpos hφ htouch
  have hslice : ContDiffAt ℝ 1 (φ t₀) x₀ := hφ.comp x₀ (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨ψ₀, r₀, hr₀, hψ₀, hψ₀eq⟩ := exists_contDiff_eq_on_closedBall hslice
  set r' : ℝ := min rA r₀ with hr'
  have hr'pos : 0 < r' := lt_min hrA hr₀
  have hIco : Icc (t₀ - rA) (t₀ + rA) ⊆ Ico 0 T := fun t ht ↦
    ⟨(hIcc ht).1.le, (hIcc ht).2⟩
  -- bounds on `u`
  have hucont : ContinuousOn (fun z : ℝ × 𝔼 ↦ u z.1 z.2) (Ico 0 T ×ˢ univ) := hu.continuousOn
  have hKsub : ∀ ρ : ℝ, Icc (t₀ - rA) (t₀ + rA) ×ˢ closedBall x₀ ρ ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun ρ z hz ↦ ⟨hIco hz.1, mem_univ _⟩
  obtain ⟨Lu, hLu⟩ := (hu.mono (hKsub r')).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall x₀ r'))
  have hbdd : ∀ k : ℕ, ∃ M : ℝ, ∀ t ∈ Icc (t₀ - rA) (t₀ + rA), ∀ y : 𝔼, ‖y - x₀‖ ≤ k →
      |u t y| ≤ M := fun k ↦ by
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod
      (isCompact_closedBall x₀ (k : ℝ))).exists_bound_of_continuousOn (hucont.mono (hKsub k))
    exact ⟨M, fun t ht y hy ↦ hM (t, y) ⟨ht, by rwa [mem_closedBall, dist_eq_norm]⟩⟩
  choose Mu hMu using hbdd
  set N : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range (k + 1), |Mu j| with hN
  have hNmono : Monotone N := fun i j hij ↦
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ abs_nonneg _
  have hMN : ∀ k, Mu k ≤ N k := fun k ↦ (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j ↦ |Mu j|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  have huN : ∀ t ∈ Icc (t₀ - rA) (t₀ + rA), ∀ y : 𝔼, |u t y| ≤ N ⌈‖y - x₀‖⌉₊ := fun t ht y ↦
    (hMu _ t ht y (Nat.le_ceil _)).trans (hMN _)
  -- the dominating function and the test function
  set B : 𝔼 → ℝ := fun y ↦ 2 * N ⌈‖y - x₀‖⌉₊ + |ψ₀ y| + |ψ₀ x₀| + 1 with hB
  have hBbdd : ∀ r : ℝ, ∃ M : ℝ, ∀ y, ‖y - x₀‖ ≤ r → B y ≤ M := fun r ↦ by
    obtain ⟨C, hC⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
      hψ₀.continuous.continuousOn
    refine ⟨2 * N ⌈r⌉₊ + C + |ψ₀ x₀| + 1, fun y hy ↦ ?_⟩
    have h1 := hNmono (Nat.ceil_mono hy)
    have h2 := hC y (by rwa [mem_closedBall, dist_eq_norm])
    rw [Real.norm_eq_abs] at h2
    simp only [hB]
    linarith
  obtain ⟨χ, hχ, hχ0, hχz, hχB⟩ := exists_contDiff_dominating x₀ (half_pos hr'pos) hBbdd
  set ψ : 𝔼 → ℝ := fun y ↦ ψ₀ y - ‖y - x₀‖ ^ 2 - χ y with hψdef
  have hQ : ContDiff ℝ 1 (fun y : 𝔼 ↦ ‖y - x₀‖ ^ 2 + χ y) :=
    ((contDiff_id.sub contDiff_const).norm_sq ℝ).add hχ
  have hψ : ContDiff ℝ 1 ψ := by
    have : ψ = fun y ↦ ψ₀ y - (‖y - x₀‖ ^ 2 + χ y) := funext fun y ↦ by simp only [hψdef]; ring
    rw [this]
    exact hψ₀.sub hQ
  have hχx₀ : χ x₀ = 0 := hχz x₀ (by
    rw [sub_self, norm_zero]
    exact (half_pos hr'pos).le)
  have hψx₀ : ψ x₀ = φ t₀ x₀ := by
    simp only [hψdef, sub_self, norm_zero, hχx₀]
    rw [hψ₀eq x₀ (mem_closedBall_self hr₀.le)]
    ring
  -- `∇ψ(x₀) = p₀`, and continuity of `∇ψ`
  have hgradx₀ : gradient ψ x₀ = p₀ := by
    have hmin : IsLocalMin (fun y : 𝔼 ↦ ‖y - x₀‖ ^ 2 + χ y) x₀ :=
      Eventually.of_forall fun y ↦ by
        have h0 : ‖x₀ - x₀‖ ^ 2 + χ x₀ = 0 := by
          rw [sub_self, norm_zero, hχx₀]
          norm_num
        change ‖x₀ - x₀‖ ^ 2 + χ x₀ ≤ ‖y - x₀‖ ^ 2 + χ y
        rw [h0]
        exact add_nonneg (sq_nonneg _) (hχ0 y)
    have h1 : fderiv ℝ (fun y : 𝔼 ↦ ‖y - x₀‖ ^ 2 + χ y) x₀ = 0 := hmin.fderiv_eq_zero
    have h2 : fderiv ℝ ψ x₀ = fderiv ℝ ψ₀ x₀ := by
      have : ψ = fun y ↦ ψ₀ y - (‖y - x₀‖ ^ 2 + χ y) := funext fun y ↦ by
        simp only [hψdef]
        ring
      rw [this, fderiv_fun_sub (hψ₀.differentiable one_ne_zero x₀)
        (hQ.differentiable one_ne_zero x₀), h1, sub_zero]
    have h3 : fderiv ℝ ψ₀ x₀ = fderiv ℝ (φ t₀) x₀ := Filter.EventuallyEq.fderiv_eq
      (eventually_of_mem (closedBall_mem_nhds x₀ hr₀) hψ₀eq)
    rw [hp₀, gradient, gradient, h2, h3]
  have hgc : Continuous (gradient ψ) :=
    (toDual ℝ 𝔼).symm.continuous.comp (hψ.continuous_fderiv one_ne_zero)
  obtain ⟨ρψ, hρψ, hψc⟩ : ∃ ρψ > 0, ∀ y, ‖y - x₀‖ < ρψ → ‖gradient ψ y - p₀‖ < ρH := by
    obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp (hgc.continuousAt (x := x₀)) ρH hρH
    exact ⟨δ, hδ, fun y hy ↦ by
      have := h (x := y) (by rwa [dist_eq_norm])
      rwa [dist_eq_norm, hgradx₀] at this⟩
  -- the time step
  set C₁ : ℝ := |q₀| + η + Lu with hC₁
  have hC₁pos : 0 ≤ C₁ := by positivity
  set ρs : ℝ := min r' (min (ρH / 2) (ρψ / 2)) with hρs
  have hρspos : 0 < ρs := lt_min hr'pos (lt_min (half_pos hρH) (half_pos hρψ))
  set h : ℝ := min rA (min (hI / 2) (ρs ^ 2 / (C₁ + 1))) with hh
  have hhpos : 0 < h := lt_min hrA (lt_min (half_pos hhI) (by positivity))
  have hhrA : h ≤ rA := min_le_left _ _
  have hC₁h : C₁ * h ≤ ρs ^ 2 := by
    have h1 : h ≤ ρs ^ 2 / (C₁ + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : C₁ * h ≤ C₁ * (ρs ^ 2 / (C₁ + 1)) := mul_le_mul_of_nonneg_left h1 hC₁pos
    have h3 : C₁ * (ρs ^ 2 / (C₁ + 1)) ≤ ρs ^ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [sq_nonneg ρs]
    exact h2.trans h3
  have hab : ∀ t ∈ Ioo (t₀ - h) (t₀ + h), |t - t₀| ≤ rA ∧ t ∈ Icc (t₀ - rA) (t₀ + rA) :=
    fun t ht ↦ ⟨by rw [abs_le]; constructor <;> linarith [ht.1, ht.2],
      ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩
  set w : ℝ → 𝔼 → ℝ := fun t y ↦ u t y - ψ y with hw
  -- value at `x₀` and lower bound inside the ball
  have hwx₀ : ∀ t ∈ Ioo (t₀ - h) (t₀ + h), w t x₀ ≤ Lu * |t - t₀| := fun t ht ↦ by
    have h1 := hLu.dist_le_mul (t, x₀) ⟨(hab t ht).2, mem_closedBall_self hr'pos.le⟩ (t₀, x₀)
      ⟨⟨by linarith, by linarith⟩, mem_closedBall_self hr'pos.le⟩
    rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
    simp only [hw, hψx₀, ← heq]
    linarith [le_abs_self (u t x₀ - u t₀ x₀)]
  have hwin : ∀ t ∈ Ioo (t₀ - h) (t₀ + h), ∀ y, ‖y - x₀‖ ≤ r' →
      q₀ * (t - t₀) - η * |t - t₀| + ‖y - x₀‖ ^ 2 ≤ w t y := fun t ht y hy ↦ by
    obtain ⟨h1, h2⟩ := hloc t y (hab t ht).1 (hy.trans (min_le_left _ _))
    have h3 : ψ₀ y = φ t₀ y := hψ₀eq y (by
      rw [mem_closedBall, dist_eq_norm]
      exact hy.trans (min_le_right _ _))
    simp only [hw, hψdef, h3]
    linarith [(abs_le.mp h2).1, hχ0 y]
  obtain ⟨m, hmleast, hmconf, hmle, hmcont⟩ := exists_isLeast_of_confined (w := w) (x₀ := x₀)
    (a := t₀ - h) (b := t₀ + h) (r := r') (ρ := ρs) (Λ := Lu) hr'pos.le Lu.coe_nonneg
    (fun t ht ↦ by
      have h1 : ContinuousOn (fun y : 𝔼 ↦ u t y) (closedBall x₀ r') :=
        hucont.comp (Continuous.prodMk_right t).continuousOn fun y _ ↦
          ⟨hIco (hab t ht).2, mem_univ _⟩
      exact h1.sub hψ.continuous.continuousOn)
    (fun t ht y hy ↦ by
      have h1 := hχB y (by linarith)
      have h2 := huN t (hab t ht).2 y
      have h3 := huN t (hab t ht).2 x₀
      have h4 : N ⌈‖x₀ - x₀‖⌉₊ ≤ N ⌈‖y - x₀‖⌉₊ := hNmono (Nat.ceil_mono (by simp))
      have h5 : w t x₀ ≤ |u t x₀| + |ψ₀ x₀| := by
        simp only [hw, hψdef, sub_self, norm_zero, hχx₀]
        linarith [le_abs_self (u t x₀), neg_abs_le (ψ₀ x₀)]
      have h6 : -|u t y| - |ψ₀ y| + ‖y - x₀‖ ^ 2 + χ y ≤ w t y := by
        simp only [hw, hψdef]
        linarith [neg_abs_le (u t y), le_abs_self (ψ₀ y)]
      simp only [hB] at h1
      linarith [sq_nonneg ‖y - x₀‖])
    (fun t ht y hy hle' ↦ by
      have h1 := hwin t ht y hy
      have h2 := hwx₀ t ht
      have h3 : |t - t₀| ≤ h := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      have h4 : ‖y - x₀‖ ^ 2 ≤ C₁ * |t - t₀| := by
        have hq : -(|q₀| * |t - t₀|) ≤ q₀ * (t - t₀) := by
          rw [← abs_mul]
          exact neg_abs_le _
        rw [hC₁]
        linarith
      have h5 : ‖y - x₀‖ ^ 2 ≤ ρs ^ 2 := h4.trans ((mul_le_mul_of_nonneg_left h3 hC₁pos).trans hC₁h)
      exact abs_le_of_sq_le_sq' h5 hρspos.le |>.2)
    (fun t ht s hs y hy ↦ by
      have h1 := hLu.dist_le_mul (t, y) ⟨(hab t ht).2, by rwa [mem_closedBall, dist_eq_norm]⟩
        (s, y) ⟨(hab s hs).2, by rwa [mem_closedBall, dist_eq_norm]⟩
      rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq] at h1
      simp only [hw]
      rw [sub_sub_sub_cancel_right]
      exact h1)
  -- Definition 13 on `(t₀ − h, t₀ + h)`
  have ha0 : 0 ≤ t₀ - h := (hIcc (show t₀ - h ∈ Icc (t₀ - rA) (t₀ + rA) from
    ⟨by linarith, by linarith⟩)).1.le
  have hbT : t₀ + h ≤ T := (hIcc (show t₀ + h ∈ Icc (t₀ - rA) (t₀ + rA) from
    ⟨by linarith, by linarith⟩)).2.le
  have hgF : ∀ i : ℝ, Continuous fun y : 𝔼 ↦ H i y (gradient ψ y) := fun i ↦
    hH.comp (continuous_const.prodMk (continuous_id.prodMk hgc))
  set S : ℝ → ℝ := fun t ↦
    sSup ((fun y ↦ H (I t) y (gradient ψ y)) '' {y | u t y - ψ y = m t}) with hS
  have hSne : ∀ t ∈ Ioo (t₀ - h) (t₀ + h),
      ((fun y ↦ H (I t) y (gradient ψ y)) '' {y | u t y - ψ y = m t}).Nonempty := fun t ht ↦ by
    obtain ⟨y, hy⟩ := (hmleast t ht).1
    exact ⟨_, y, hy, rfl⟩
  have hSbdd : ∀ t ∈ Ioo (t₀ - h) (t₀ + h),
      BddAbove ((fun y ↦ H (I t) y (gradient ψ y)) '' {y | u t y - ψ y = m t}) := fun t ht ↦
    ((isCompact_closedBall x₀ ρs).bddAbove_image (hgF (I t)).continuousOn).mono
      (image_mono fun y hy ↦ by
        rw [mem_closedBall, dist_eq_norm]
        exact hmconf t ht y hy)
  obtain ⟨-, hSli, hdist⟩ := hsup (t₀ - h) (t₀ + h) ha0 (by linarith) hbT ψ (‖x₀‖ + ρs) m S hψ
    (fun t ht ↦ hmleast t ht)
    (fun t ht y hy ↦ by
      have h1 := hmconf t ht y hy
      have h2 := norm_le_insert' y x₀
      linarith)
    (fun t ht ↦ isLUB_csSup (hSne t ht) (hSbdd t ht))
  have h12 : t₀ - h / 2 ∈ Ioo (t₀ - h) (t₀ + h) := ⟨by linarith, by linarith⟩
  have h0m : t₀ ∈ Ioo (t₀ - h) (t₀ + h) := ⟨by linarith, by linarith⟩
  have hint := neg_integral_le_sub_of_forall_integral_le hmcont hSli hdist h12 h0m (by linarith)
  have hm0 : m t₀ ≤ 0 := by
    have h1 := hmle t₀ h0m
    simp only [hw, hψx₀, heq, sub_self] at h1
    exact h1
  have hm1 : -(q₀ + η) * (h / 2) ≤ m (t₀ - h / 2) := by
    obtain ⟨y, hy⟩ := (hmleast _ h12).1
    have h1 := hmconf _ h12 y hy
    have h2 := hwin _ h12 y (h1.trans (min_le_left _ _))
    have h3 : |t₀ - h / 2 - t₀| = h / 2 := by
      rw [show t₀ - h / 2 - t₀ = -(h / 2) by ring, abs_neg, abs_of_pos (by positivity)]
    rw [h3] at h2
    have h4 : w (t₀ - h / 2) y = m (t₀ - h / 2) := hy
    have h5 : q₀ * (t₀ - h / 2 - t₀) = -(q₀ * (h / 2)) := by ring
    linarith [sq_nonneg ‖y - x₀‖]
  have hSle : ∀ t ∈ Ioo (t₀ - h) (t₀ + h), Î t ≤ I t → S t ≤ H₀ + η := fun t ht hIt ↦ by
    refine csSup_le (hSne t ht) ?_
    rintro _ ⟨y, hy, rfl⟩
    have h1 : ‖y - x₀‖ ≤ ρs := hmconf t ht y hy
    have h2 : ‖y - x₀‖ < ρH := lt_of_le_of_lt h1 (lt_of_le_of_lt
      ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρH))
    have h3 : ‖y - x₀‖ < ρψ := lt_of_le_of_lt h1 (lt_of_le_of_lt
      ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hρψ))
    have h4 : |t - t₀| < hI := by
      have : h ≤ hI / 2 := (min_le_right _ _).trans (min_le_left _ _)
      rw [abs_lt]
      constructor <;> linarith [ht.1, ht.2]
    exact (hHanti y _ hIt).trans (hHc _ _ _ (hÎc t h4) h2 (hψc y h3)).le
  have hSint : IntervalIntegrable S volume (t₀ - h / 2) t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
      (hSli.integrableOn_compact_subset
        (fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩) isCompact_Icc)
  have hSup : ∫ t in (t₀ - h / 2)..t₀, S t ≤ ∫ _ in (t₀ - h / 2)..t₀, (H₀ + η) := by
    refine intervalIntegral.integral_mono_ae_restrict (by linarith) hSint
      intervalIntegrable_const ?_
    have hsubset : Icc (t₀ - h / 2) t₀ ⊆ Ioo 0 T := fun t ht ↦
      hIcc ⟨by linarith [ht.1], by linarith [ht.2]⟩
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsubset hle,
      ae_restrict_mem measurableSet_Icc] with t hIt ht
    exact hSle t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hIt
  rw [intervalIntegral.integral_const, smul_eq_mul, show t₀ - (t₀ - h / 2) = h / 2 by ring]
    at hSup
  have h9 : (q₀ + H₀) * h = -3 * η * h := by
    rw [hη]
    ring
  nlinarith [mul_pos hηpos hhpos]

end CalvezLam.Internal
