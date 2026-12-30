/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.EvolClass
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data

/-!
# The solution class with a source term (internal)

`IsSrcSol Ω a b p c p0 s t F u` is the class `IsEvolSol` of the scalar evolution operator with
the right side `0` replaced by a source `F`: `u` is continuous on `Ω̄ × [s, t]`, a strong solution
of `u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = F` (in `W^{2,1}_{N+1}` on compact subcylinders of
`Ω × (s, t)`), has a spatial gradient continuous on `Ω̄ × (s, t]` and satisfies
`p · D u + p⁰ u = 0` on `∂Ω × (s, t]`.

Each component of a solution of the cooperative system (3.9) of Lam–Lou is in this class, with
the coupling `∑_ℓ c_{kℓ} u_ℓ` as source. The class is linear in `(F, u)`; under `EvolHyp` the
weak maximum principle with a source (`wmp_source`) gives the bound
`|u| ≤ e^{k (t' − s)} (M + G (t' − s))` from `|u(·, s)| ≤ M` and `|F| ≤ G`
(`IsSrcSol.abs_le`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol.comb`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSrcSol.abs_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped RealInnerProductSpace

variable {N : ℕ}

/-- A combination `μ u − v` of strong solutions with right sides `F`, `G` is a strong solution
with right side `μ F − G`. -/
theorem strongSol_comb' {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c F G u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : LamLou.IsParabolicStrongSolution q Q a b c F u)
    (hv : LamLou.IsParabolicStrongSolution q Q a b c G v) :
    LamLou.IsParabolicStrongSolution q Q a b c (fun X => μ * F X - G X)
      (fun X => μ * u X - v X) := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu
  obtain ⟨vt, vx, vxx, hW', heq'⟩ := hv
  refine ⟨fun X => μ * ut X - vt X, fun i X => μ * ux i X - vx i X,
    fun i j X => μ * uxx i j X - vxx i j X, Ch01KS.isW21pSobolev_comb μ hW hW', ?_⟩
  filter_upwards [heq, heq'] with X hX hX'
  have e : μ * ut X - vt X - ∑ i, ∑ j, a X i j * (μ * uxx i j X - vxx i j X) -
      ∑ i, b X i * (μ * ux i X - vx i X) - c X * (μ * u X - v X) =
      μ * (ut X - ∑ i, ∑ j, a X i j * uxx i j X - ∑ i, b X i * ux i X - c X * u X) -
      (vt X - ∑ i, ∑ j, a X i j * vxx i j X - ∑ i, b X i * vx i X - c X * v X) := by
    simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    ring_nf
  rw [e, hX, hX']

/-- **Solution class with a source on `[s, t]`.** `u` is continuous on `Ω̄ × [s, t]`, a strong
solution (right side `F`, exponent `N + 1`) on every open `Q'` with compact closure in
`Ω × (s, t)`, and has a spatial gradient `Du` continuous on `Ω̄ × (s, t]` with
`p · D u + p⁰ u = 0` on `∂Ω × (s, t]`. -/
structure IsSrcSol (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
    (b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
    (c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) (s t : ℝ)
    (F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ) : Prop where
  cont : ContinuousOn u (closure Ω ×ˢ Icc s t)
  strong : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
    closure Q' ⊆ Ω ×ˢ Ioo s t →
    LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c F u
  grad : ∃ Du : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ,
    ContinuousOn Du (closure Ω ×ˢ Ioc s t) ∧
    (∀ X ∈ Ω ×ˢ Ioc s t, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) ∧
    ∀ X ∈ frontier Ω ×ˢ Ioc s t, Du X (p X) + p0 X * u X = 0

variable {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}

/-- Solutions of the homogeneous class are source solutions with `F = 0`. -/
theorem IsEvolSol.isSrcSol {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsEvolSol Ω a b p c p0 s t u) : IsSrcSol Ω a b p c p0 s t (fun _ => 0) u :=
  ⟨hu.cont, hu.strong, hu.grad⟩

namespace IsSrcSol

/-- Source solutions with `F = 0` are solutions of the homogeneous class. -/
theorem isEvolSol {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t (fun _ => 0) u) : IsEvolSol Ω a b p c p0 s t u :=
  ⟨hu.cont, hu.strong, hu.grad⟩

/-- `μ u − v` of two source solutions is a source solution with source `μ F − G`. -/
theorem comb {F G u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsSrcSol Ω a b p c p0 s t F u) (hv : IsSrcSol Ω a b p c p0 s t G v) :
    IsSrcSol Ω a b p c p0 s t (fun X => μ * F X - G X) (fun X => μ * u X - v X) := by
  have hu1 := hu.cont
  have hv1 := hv.cont
  have hc : ContinuousOn (fun X => μ * u X - v X) (closure Ω ×ˢ Icc s t) := by
    fun_prop
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  obtain ⟨Dv, hDc', hDd', hBc'⟩ := hv.grad
  have hDc2 : ContinuousOn (fun X => μ • Du X - Dv X) (closure Ω ×ˢ Ioc s t) := by
    fun_prop
  refine ⟨hc, fun Q' h1 h2 h3 => strongSol_comb' μ (hu.strong Q' h1 h2 h3)
    (hv.strong Q' h1 h2 h3), ⟨fun X => μ • Du X - Dv X, hDc2, fun X hX => ?_, fun X hX => ?_⟩⟩
  · exact ((hDd X hX).const_smul μ).sub (hDd' X hX)
  have h1 := hBc X hX
  have h2 := hBc' X hX
  simp only [sub_apply, smul_apply, smul_eq_mul]
  linear_combination μ * h1 - h2

/-- The zero function is a source solution with source `0`. -/
theorem zero : IsSrcSol Ω a b p c p0 s t (fun _ => 0) (fun _ => 0) :=
  Ch03Per.IsEvolSol.isSrcSol (IsEvolSol.zero (Ω := Ω) (a := a) (b := b) (p := p) (c := c)
    (p0 := p0) (s := s) (t := t))

/-- Change of the source on `Ω × (s, t)`. -/
theorem congr_src {F G u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) (hFG : ∀ X ∈ Ω ×ˢ Ioo s t, F X = G X) :
    IsSrcSol Ω a b p c p0 s t G u := by
  refine ⟨hu.cont, fun Q' h1 h2 h3 => ?_, hu.grad⟩
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu.strong Q' h1 h2 h3
  refine ⟨ut, ux, uxx, hW, ?_⟩
  filter_upwards [heq, ae_restrict_mem h1.measurableSet] with X hX hXQ
  rw [hX, hFG X (h3 (subset_closure hXQ))]

/-- `μ u` is a source solution with source `μ F`. -/
theorem smul {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (μ : ℝ)
    (hu : IsSrcSol Ω a b p c p0 s t F u) :
    IsSrcSol Ω a b p c p0 s t (fun X => μ * F X) (fun X => μ * u X) := by
  simpa using hu.comb μ zero

/-- The sum of two source solutions. -/
theorem add {F G u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) (hv : IsSrcSol Ω a b p c p0 s t G v) :
    IsSrcSol Ω a b p c p0 s t (fun X => F X + G X) (fun X => u X + v X) := by
  simpa [sub_neg_eq_add] using hu.comb 1 (hv.smul (-1))

/-- The difference of two source solutions. -/
theorem sub {F G u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) (hv : IsSrcSol Ω a b p c p0 s t G v) :
    IsSrcSol Ω a b p c p0 s t (fun X => F X - G X) (fun X => u X - v X) := by
  simpa using hu.comb 1 hv

/-- Restriction to a later subinterval. -/
theorem mono_left {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s' : ℝ} (hs : s ≤ s')
    (hu : IsSrcSol Ω a b p c p0 s t F u) : IsSrcSol Ω a b p c p0 s' t F u := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hI : Ioc s' t ⊆ Ioc s t := Ioc_subset_Ioc_left hs
  refine ⟨hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_left hs)),
    fun Q' h1 h2 h3 => hu.strong Q' h1 h2 (h3.trans (prod_mono subset_rfl
      (Ioo_subset_Ioo_left hs))),
    ⟨Du, hDc.mono (prod_mono subset_rfl hI), fun X hX => hDd X ⟨hX.1, hI hX.2⟩,
      fun X hX => hBc X ⟨hX.1, hI hX.2⟩⟩⟩

/-- Restriction to an earlier subinterval. -/
theorem mono_right {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {t' : ℝ} (ht : t' ≤ t)
    (hu : IsSrcSol Ω a b p c p0 s t F u) : IsSrcSol Ω a b p c p0 s t' F u := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hI : Ioc s t' ⊆ Ioc s t := Ioc_subset_Ioc_right ht
  refine ⟨hu.cont.mono (prod_mono subset_rfl (Icc_subset_Icc_right ht)),
    fun Q' h1 h2 h3 => hu.strong Q' h1 h2 (h3.trans (prod_mono subset_rfl
      (Ioo_subset_Ioo_right ht))),
    ⟨Du, hDc.mono (prod_mono subset_rfl hI), fun X hX => hDd X ⟨hX.1, hI hX.2⟩,
      fun X hX => hBc X ⟨hX.1, hI hX.2⟩⟩⟩

variable {lam Λ k : ℝ}

/-- **Upper bound with a source** (`wmp_source`): `u(·, s) ≤ M`, `F ≤ G` on `Ω × (s, t)`,
`M, G ≥ 0` ⇒ `u ≤ e^{k (t' − s)} (M + G (t' − s))` on `Ω̄ × [s, t]`. -/
theorem le_of_le (hH : EvolHyp Ω lam Λ k a b p c p0) {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) {M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, F X ≤ G) (h0 : ∀ x ∈ closure Ω, u (x, s) ≤ M) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') ≤ Real.exp (k * (t' - s)) * (M + G * (t' - s)) := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hm : MeasurableSet (Ω ×ˢ Ioo s t) :=
    hH.hΩ.isOpen.measurableSet.prod measurableSet_Ioo
  exact wmp_source (f := F) hH.hN hH.hΩ hH.hlam
    (hH.hco.mono (prod_mono subset_rfl (subset_univ _))) hH.hk
    (fun X hX => hH.hck X ⟨hX.1, mem_univ _⟩) hu.cont
    (fun Q' h1 h2 h3 => Ch01Harnack.strongSol_sub (hu.strong Q' h1 h2 h3)) hG
    ((ae_restrict_mem hm).mono fun X hX => hF X hX) hDc hDd (fun X hX => (hBc X hX).le)
    (fun X hX => hH.hobl X ⟨hX.1, mem_univ _⟩) hM h0

/-- **Sup bound with a source**: `|u(·, s)| ≤ M`, `|F| ≤ G` on `Ω × (s, t)` ⇒
`|u| ≤ e^{k (t' − s)} (M + G (t' − s))` on `Ω̄ × [s, t]`. -/
theorem abs_le (hH : EvolHyp Ω lam Λ k a b p c p0) {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) {M G : ℝ} (hM : 0 ≤ M) (hG : 0 ≤ G)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, |F X| ≤ G) (h0 : ∀ x ∈ closure Ω, |u (x, s)| ≤ M) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t,
      |u (x, t')| ≤ Real.exp (k * (t' - s)) * (M + G * (t' - s)) := by
  intro x hx t' ht'
  refine _root_.abs_le.2 ⟨?_, hu.le_of_le hH hM hG (fun X hX => (_root_.abs_le.1 (hF X hX)).2)
    (fun y hy => (_root_.abs_le.1 (h0 y hy)).2) x hx t' ht'⟩
  have h := (hu.smul (-1)).le_of_le hH hM hG
    (fun X hX => by linarith [(_root_.abs_le.1 (hF X hX)).1])
    (fun y hy => by linarith [(_root_.abs_le.1 (h0 y hy)).1]) x hx t' ht'
  linarith

/-- **Uniqueness with a source**: two source solutions with the same source and the same initial
value agree. -/
theorem eqOn (hH : EvolHyp Ω lam Λ k a b p c p0) {F u v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u) (hv : IsSrcSol Ω a b p c p0 s t F v)
    (h0 : ∀ x ∈ closure Ω, u (x, s) = v (x, s)) :
    ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, u (x, t') = v (x, t') := by
  intro x hx t' ht'
  have h := (hu.sub hv).abs_le hH le_rfl le_rfl (fun X _ => by simp)
    (fun y hy => by simp [h0 y hy]) x hx t' ht'
  simp only [zero_mul, add_zero, mul_zero] at h
  linarith [abs_nonneg (u (x, t') - v (x, t')), _root_.abs_le.1 h]

end IsSrcSol

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
