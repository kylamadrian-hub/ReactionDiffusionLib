/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.NearBoundary.ChartLocal
public import ReactionDiffusionLib.ObliqueProblem.Internal.NearBoundary.Interior

/-!
# The estimate on a compact subset of `Ω ∪ T`

The covering argument of Gilbarg–Trudinger Theorem 6.30, localized to a compact set
`K ⊆ Ω ∪ T`:

* `exists_local_estimate`: every `p ∈ Ω ∪ T` has an open neighbourhood `O` on which (intersected
  with `Ω`) the estimate holds: a ball with `ball p (2r) ⊆ Ω` if `p ∈ Ω`
  (`exists_ball_estimate`), the chart neighbourhood `ch.subDomain ρ` of a chart centred at `p`
  if `p ∈ T` (`exists_chart_local_estimate_portion`);
* `exists_estimate_of_isCompact`: finitely many such neighbourhoods cover `K`; a Lebesgue number
  `ε` of the cover separates near pairs (estimated in one neighbourhood) from far pairs
  (estimated by the sup bound of `D²u`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.NearBoundary

open Set Metric Filter Topology TauCeti.PDE ReactionDiffusionLib.ObliqueProblem.Thm630
  ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal

variable {m : ℕ} {α : ℝ≥0} {Ω T : Set (EuclideanSpace ℝ (Fin (m + 1)))}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- **Local estimate at a point of `Ω ∪ T`.** Every `p ∈ Ω ∪ T` has an open neighbourhood `O`
such that, under the hypotheses `NearBoundary.Hyps`, `|Du|, |D²u| ≤ C (M₀ + Mφ + Mf)` on `O ∩ Ω`
and `D²u` is `α`-Hölder on `O ∩ Ω` with constant `C (M₀ + Mφ + Mf)`. -/
theorem exists_local_estimate (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hT : IsC2AlphaBoundaryPortion (Nat.succ_pos m) Ω T α) {lam Lam M_coeff κ : ℝ}
    (hlam : 0 < lam) (hM : 0 ≤ M_coeff) (hκ : 0 < κ) {p : Eₘ} (hp : p ∈ Ω ∪ T) :
    ∃ O : Set Eₘ, IsOpen O ∧ p ∈ O ∧ ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps Ω T α lam Lam M_coeff κ a b β c γ u φ Du M₀ Mφ Mf →
        (∀ x ∈ O ∩ Ω, ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
        HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) (O ∩ Ω) := by
  rcases hp with hpΩ | hpT
  · obtain ⟨r₀, hr₀, hsub⟩ := Metric.isOpen_iff.1 hT.1 p hpΩ
    have hball : ball p (2 * (r₀ / 2)) ⊆ Ω := by rwa [show 2 * (r₀ / 2) = r₀ by ring]
    exact ⟨ball p (r₀ / 2), isOpen_ball, mem_ball_self (by positivity),
      exists_ball_estimate (T := T) (Lam := Lam) (κ := κ) h629 hα hα1 (by positivity) hball
        hlam hM⟩
  · obtain ⟨ch, hch, hUT⟩ := exists_c2AlphaChart_of_portion hT hpT
    refine ⟨ch.subDomain ch.ρ, ch.isOpen_subDomain _, ?_,
      exists_chart_local_estimate_portion h629 hα hα1 hT.1 ch hUT hlam hM hκ⟩
    have := ch.mem_subDomain_self ch.hρ
    rwa [hch] at this

/-- **The estimate on a compact subset of `Ω ∪ T`.** For a compact `K ⊆ Ω ∪ T`, under the
hypotheses `NearBoundary.Hyps`, `|Du|, |D²u| ≤ C (M₀ + Mφ + Mf)` on `K ∩ Ω` and `D²u` is
`α`-Hölder on `K ∩ Ω` with constant `C (M₀ + Mφ + Mf)`, with `C` depending only on
`m, α, Ω, T, K, λ, M_coeff, κ`. -/
theorem exists_estimate_of_isCompact (h629 : Lemma629) (hα : 0 < α) (hα1 : α < 1)
    (hT : IsC2AlphaBoundaryPortion (Nat.succ_pos m) Ω T α) {K : Set Eₘ} (hK : IsCompact K)
    (hKsub : K ⊆ Ω ∪ T) {lam Lam M_coeff κ : ℝ} (hlam : 0 < lam) (hM : 0 ≤ M_coeff)
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b β : Eₘ → Eₘ} {c γ u φ : Eₘ → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        Hyps Ω T α lam Lam M_coeff κ a b β c γ u φ Du M₀ Mφ Mf →
        (∀ x ∈ K ∩ Ω, ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf)) ∧
        HolderOnWith (C * (M₀ + Mφ + Mf)).toNNReal α (iteratedFDeriv ℝ 2 u) (K ∩ Ω) := by
  choose O hO hpO Cl hCl hloc using fun p : K ↦
    exists_local_estimate (Lam := Lam) h629 hα hα1 hT hlam hM hκ (hKsub p.2)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO fun x hx ↦ mem_iUnion.2 ⟨⟨x, hx⟩, hpO _⟩
  have hs' : K ⊆ ⋃ p : s, O p.1 := fun x hx ↦ by
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion.2 ⟨⟨p, hp⟩, hxp⟩
  obtain ⟨ε, hε, hleb⟩ := lebesgue_number_lemma_of_metric hK (fun p : s ↦ hO p.1) hs'
  set Csup : ℝ := ∑ p ∈ s, Cl p + 1 with hCsup
  have hCs0 : 0 ≤ ∑ p ∈ s, Cl p := Finset.sum_nonneg fun p _ ↦ (hCl p).le
  have hCsup0 : 0 < Csup := by positivity
  have hCls : ∀ p ∈ s, Cl p ≤ Csup := fun p hp ↦
    (Finset.single_le_sum (fun q _ ↦ (hCl q).le) hp).trans (le_add_of_nonneg_right zero_le_one)
  set Ctot : ℝ := Csup + 2 * Csup * ε ^ (-(α : ℝ)) with hCtotdef
  have hCtot : Csup ≤ Ctot := le_add_of_nonneg_right (by positivity)
  refine ⟨Ctot, by positivity, ?_⟩
  intro a b β c γ u φ Du M₀ Mφ Mf H
  set Q := M₀ + Mφ + Mf with hQ
  have hQ0 : 0 ≤ Q := by have := H.hM₀; have := H.hMφ; have := H.hMf; positivity
  have hsup : ∀ x ∈ K ∩ Ω, ‖fderiv ℝ u x‖ ≤ Csup * Q ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ Csup * Q := by
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs hx.1)
    obtain ⟨h1, h2⟩ := ((hloc p) H).1 x ⟨hxp, hx.2⟩
    have hle : Cl p * Q ≤ Csup * Q := mul_le_mul_of_nonneg_right (hCls p hp) hQ0
    exact ⟨h1.trans hle, h2.trans hle⟩
  refine ⟨fun x hx ↦ ⟨(hsup x hx).1.trans (mul_le_mul_of_nonneg_right hCtot hQ0),
    (hsup x hx).2.trans (mul_le_mul_of_nonneg_right hCtot hQ0)⟩, ?_⟩
  have hnear : ∀ x ∈ K ∩ Ω, ∀ y ∈ K ∩ Ω, dist x y < (ε.toNNReal : ℝ) →
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤
        ((Csup * Q).toNNReal : ℝ) * dist x y ^ (α : ℝ) := by
    intro x hx y hy hxy
    rw [Real.coe_toNNReal _ hε.le] at hxy
    rw [Real.coe_toNNReal _ (by positivity)]
    obtain ⟨p, hp⟩ := hleb x hx.1
    have hxo := hp (mem_ball_self hε)
    have hyo := hp (by rwa [mem_ball, dist_comm])
    have h := ((hloc p.1) H).2.dist_le ⟨hxo, hx.2⟩ ⟨hyo, hy.2⟩
    rw [Real.coe_toNNReal _ (by have := hCl p.1; positivity)] at h
    refine h.trans ?_
    gcongr
    exact hCls p.1 p.2
  have hfar : ∀ x ∈ K ∩ Ω, ∀ y ∈ K ∩ Ω,
      dist (iteratedFDeriv ℝ 2 u x) (iteratedFDeriv ℝ 2 u y) ≤ ((2 * (Csup * Q)).toNNReal : ℝ) :=
    fun x hx y hy ↦ by
      rw [dist_eq_norm, Real.coe_toNNReal _ (by positivity)]
      exact (norm_sub_le _ _).trans (by linarith [(hsup x hx).2, (hsup y hy).2])
  have hhol := HolderOnWith.of_dist_lt_of_dist_le (Real.toNNReal_pos.2 hε) hnear hfar
  refine hhol.mono_const ?_
  rw [← NNReal.coe_le_coe]
  push_cast
  rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity),
    Real.coe_toNNReal _ hε.le, Real.coe_toNNReal _ (by positivity)]
  rw [hCtotdef]
  nlinarith [Real.rpow_nonneg hε.le (-(α : ℝ))]

end ReactionDiffusionLib.ObliqueProblem.NearBoundary
