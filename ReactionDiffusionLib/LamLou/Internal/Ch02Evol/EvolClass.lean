/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSource
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data

/-!
# The solution class of the evolution operator (internal)

`IsEvolSol Ω a b c p p0 s t u`: `u` is continuous on `Ω̄ × [s, t]`, a strong solution of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = 0` (in `W^{2,1}_{N+1}` on compact subcylinders of
`Ω × (s, t)`), has a spatial gradient continuous on `Ω̄ × (s, t]` and satisfies
`p · D u + p⁰ u = 0` on `∂Ω × (s, t]`. This is the smallest regularity under which the weak
maximum principle `wmp_source` applies, so uniqueness in this class is the strongest form.

Under `EvolHyp` (bounded measurable coefficients, `c ≤ k`, oblique `p`, `p⁰ ≥ 0`, on all of
`Ω × ℝ`), the class is a linear space (`IsEvolSol.comb`, `.neg`, `.add`, `.smul`), solutions are
bounded by their initial values (`IsEvolSol.abs_le`), nonnegative initial values give
nonnegative solutions (`IsEvolSol.nonneg`), and solutions are unique (`IsEvolSol.eqOn`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.IsEvolSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolHyp`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.IsEvolSol.abs_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Evol.IsEvolSol.eqOn`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01Huska ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped RealInnerProductSpace

/-- A combination `μ u − v` of strong solutions (right side `0`) is a strong solution. -/
theorem strongSol_comb {N : ℕ} {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : LamLou.IsParabolicStrongSolution q Q a b c (fun _ => 0) u)
    (hv : LamLou.IsParabolicStrongSolution q Q a b c (fun _ => 0) v) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun _ => 0) (fun X => μ * u X - v X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  obtain ⟨vt, vx, vxx, hW', heq'⟩ := hv
  refine ⟨fun X => μ * ut X - vt X, fun i X => μ * ux i X - vx i X,
    fun i j X => μ * uxx i j X - vxx i j X, isW21pSobolev_comb μ hW hW', ?_⟩
  filter_upwards [heq, heq'] with X hX hX'
  have e : μ * ut X - vt X - ∑ i, ∑ j, a X i j * (μ * uxx i j X - vxx i j X) -
      ∑ i, b X i * (μ * ux i X - vx i X) - c X * (μ * u X - v X) =
      μ * (ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X - c X * u X) -
      (vt X - ∑ i, ∑ j, a X i j * vxx i j X - ∑ i, b X i * vx i X - c X * v X) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  rw [e, hX, hX']
  ring

/-- **Solution class of the evolution operator on `[s, t]`.** `u` is continuous on
`Ω̄ × [s, t]`, a strong solution (right side `0`, exponent `N + 1`) on every open `Q'` with compact
closure in `Ω × (s, t)`, and has a spatial gradient `Du` continuous on `Ω̄ × (s, t]` with
`p · D u + p⁰ u = 0` on `∂Ω × (s, t]`. -/
structure IsEvolSol {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (s t : ℝ)
    (u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  cont : ContinuousOn u (closure Ω ×ˢ Icc s t)
  strong : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
    closure Q' ⊆ Ω ×ˢ Ioo s t →
    LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u
  grad : ∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
    ContinuousOn Du (closure Ω ×ˢ Ioc s t) ∧
    (∀ X ∈ Ω ×ˢ Ioc s t, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
    ∀ X ∈ frontier Ω ×ˢ Ioc s t, Du X (p X) + p0 X * u X = 0

/-- **Hypotheses of the evolution operator** (all times): `Ω` smooth bounded, `N ≥ 1`, bounded
measurable coefficients with ellipticity `lam > 0` on `Ω × ℝ`, `c ≤ k` with `k ≥ 0`, `p` oblique
(`⟪p, n⟫ > 0` for the outward normal `n`) and `p⁰ ≥ 0` on `∂Ω × ℝ`. -/
structure EvolHyp {N : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin N))) (lam Λ k : ℝ)
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  hN : 0 < N
  hΩ : IsSmoothBoundedDomain Ω
  hlam : 0 < lam
  hco : CoeffBdOn (Ω ×ˢ univ) lam Λ a b c
  hk : 0 ≤ k
  hck : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), c X ≤ k
  hobl : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
    0 < inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ 0 ≤ p0 X

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}

namespace IsEvolSol

/-- `μ u − v` of two solutions is a solution. -/
theorem comb {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsEvolSol Ω a b p c p0 s t u) (hv : IsEvolSol Ω a b p c p0 s t v) :
    IsEvolSol Ω a b p c p0 s t (fun X => μ * u X - v X) := by
  have hu1 := hu.cont
  have hv1 := hv.cont
  have hc : ContinuousOn (fun X => μ * u X - v X) (closure Ω ×ˢ Icc s t) := by
    fun_prop
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  obtain ⟨Dv, hDc', hDd', hBc'⟩ := hv.grad
  have hDc2 : ContinuousOn (fun X => μ • Du X - Dv X) (closure Ω ×ˢ Ioc s t) := by
    fun_prop
  refine ⟨hc, fun Q' h1 h2 h3 => strongSol_comb μ (hu.strong Q' h1 h2 h3)
    (hv.strong Q' h1 h2 h3), ⟨fun X => μ • Du X - Dv X, hDc2, fun X hX => ?_, fun X hX => ?_⟩⟩
  · exact ((hDd X hX).const_smul μ).sub (hDd' X hX)
  have h1 := hBc X hX
  have h2 := hBc' X hX
  simp only [sub_apply, smul_apply, smul_eq_mul]
  linear_combination μ * h1 - h2

/-- The zero function is a solution. -/
theorem zero : IsEvolSol Ω a b p c p0 s t (fun _ => 0) := by
  refine ⟨continuousOn_const, fun Q' _ _ _ => ?_, ⟨fun _ => 0, continuousOn_const,
    fun X _ => hasFDerivAt_const _ _, fun X _ => by simp⟩⟩
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, ?_, ae_of_all _ fun X => by simp⟩
  simp only [Complex.ofReal_zero]
  exact ⟨MemLp.zero', fun _ => MemLp.zero', fun _ _ => MemLp.zero', MemLp.zero',
    fun _ => TauCeti.hasWeakLineDerivOn_zero, fun _ _ => TauCeti.hasWeakLineDerivOn_zero,
    TauCeti.hasWeakLineDerivOn_zero⟩

/-- `μ u` of a solution is a solution. -/
theorem smul {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsEvolSol Ω a b p c p0 s t u) : IsEvolSol Ω a b p c p0 s t (fun X => μ * u X) := by
  simpa using hu.comb μ zero

/-- The negative of a solution is a solution. -/
theorem neg {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) : IsEvolSol Ω a b p c p0 s t (fun X => -u X) := by
  simpa using hu.smul (-1)

/-- The sum of two solutions is a solution. -/
theorem add {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) (hv : IsEvolSol Ω a b p c p0 s t v) :
    IsEvolSol Ω a b p c p0 s t (fun X => u X + v X) := by
  simpa [sub_neg_eq_add] using hu.comb 1 hv.neg

/-- The difference of two solutions is a solution. -/
theorem sub {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) (hv : IsEvolSol Ω a b p c p0 s t v) :
    IsEvolSol Ω a b p c p0 s t (fun X => u X - v X) := by
  simpa using hu.comb 1 hv

/-- Restriction to a later subinterval `[s', t] ⊆ [s, t]`. -/
theorem mono_left {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s' : ℝ} (hs : s ≤ s')
    (hu : IsEvolSol Ω a b p c p0 s t u) : IsEvolSol Ω a b p c p0 s' t u := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hI : Ioc s' t ⊆ Ioc s t := Ioc_subset_Ioc_left hs
  refine ⟨hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_left hs)),
    fun Q' h1 h2 h3 => hu.strong Q' h1 h2 (h3.trans (prod_mono subset_rfl
      (Ioo_subset_Ioo_left hs))),
    ⟨Du, hDc.mono (prod_mono subset_rfl hI), fun X hX => hDd X ⟨hX.1, hI hX.2⟩,
      fun X hX => hBc X ⟨hX.1, hI hX.2⟩⟩⟩

/-- Restriction to an earlier subinterval `[s, t'] ⊆ [s, t]`. -/
theorem mono_right {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {t' : ℝ} (ht : t' ≤ t)
    (hu : IsEvolSol Ω a b p c p0 s t u) : IsEvolSol Ω a b p c p0 s t' u := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hI : Ioc s t' ⊆ Ioc s t := Ioc_subset_Ioc_right ht
  refine ⟨hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right ht)),
    fun Q' h1 h2 h3 => hu.strong Q' h1 h2 (h3.trans (prod_mono subset_rfl
      (Ioo_subset_Ioo_right ht))),
    ⟨Du, hDc.mono (prod_mono subset_rfl hI), fun X hX => hDd X ⟨hX.1, hI hX.2⟩,
      fun X hX => hBc X ⟨hX.1, hI hX.2⟩⟩⟩

variable {lam Λ k : ℝ}

/-- **Upper bound** (`wmp_source` with `F = 0`): `u(·, s) ≤ M`, `M ≥ 0` ⇒
`u ≤ e^{k (t' − s)} M` on `Ω̄ × [s, t]`. -/
theorem le_of_le (hH : EvolHyp Ω lam Λ k a b p c p0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x ∈ closure Ω, u (x, s) ≤ M) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') ≤ Real.exp (k * (t' - s)) * M := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  intro x hx t' ht'
  have h := wmp_source (f := fun _ => 0) (F := 0) hH.hN hH.hΩ hH.hlam
    (hH.hco.mono (prod_mono subset_rfl (subset_univ _))) hH.hk
    (fun X hX => hH.hck X ⟨hX.1, mem_univ _⟩) hu.cont
    (fun Q' h1 h2 h3 => Ch01Harnack.strongSol_sub (hu.strong Q' h1 h2 h3)) le_rfl
    (ae_of_all _ fun _ => le_rfl) hDc hDd (fun X hX => (hBc X hX).le)
    (fun X hX => hH.hobl X ⟨hX.1, mem_univ _⟩) hM h0 x hx t' ht'
  simpa using h

/-- **Sup bound**: `|u(·, s)| ≤ M` ⇒ `|u| ≤ e^{k (t' − s)} M` on `Ω̄ × [s, t]`. -/
theorem abs_le (hH : EvolHyp Ω lam Λ k a b p c p0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) {M : ℝ} (hM : 0 ≤ M)
    (h0 : ∀ x ∈ closure Ω, |u (x, s)| ≤ M) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, |u (x, t')| ≤ Real.exp (k * (t' - s)) * M := by
  intro x hx t' ht'
  refine _root_.abs_le.2 ⟨?_, hu.le_of_le hH hM (fun y hy => (_root_.abs_le.1 (h0 y hy)).2)
    x hx t' ht'⟩
  have h := hu.neg.le_of_le hH hM (fun y hy => by linarith [(_root_.abs_le.1 (h0 y hy)).1])
    x hx t' ht'
  linarith

/-- **Positivity**: `u(·, s) ≥ 0` ⇒ `u ≥ 0` on `Ω̄ × [s, t]`. -/
theorem nonneg (hH : EvolHyp Ω lam Λ k a b p c p0) {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) (h0 : ∀ x ∈ closure Ω, 0 ≤ u (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, 0 ≤ u (x, t') := by
  intro x hx t' ht'
  have h := hu.neg.le_of_le hH le_rfl (fun y hy => by linarith [h0 y hy]) x hx t' ht'
  simp only [mul_zero] at h
  linarith

/-- **Uniqueness**: two solutions with the same initial value agree on `Ω̄ × [s, t]`. -/
theorem eqOn (hH : EvolHyp Ω lam Λ k a b p c p0) {u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) (hv : IsEvolSol Ω a b p c p0 s t v)
    (h0 : ∀ x ∈ closure Ω, u (x, s) = v (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') = v (x, t') := by
  intro x hx t' ht'
  have h := (hu.sub hv).abs_le hH le_rfl (fun y hy => by simp [h0 y hy]) x hx t' ht'
  simp only [mul_zero] at h
  linarith [abs_nonneg (u (x, t') - v (x, t')), _root_.abs_le.1 h]

end IsEvolSol

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol
