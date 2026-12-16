/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6Transl
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_7
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Krylov, Theorem 2.1.6 (p. 50) for `p ∈ [1, ∞)`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 50:

"**6. Theorem.** The set `(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `L_p(ℝ^{d+1})` for any
`p ∈ [1, ∞)`."

Here `λ > 0` (the standing assumption of §2.1, p. 45). Krylov sets the proof as an exercise,
"almost identical to that of Theorem 1.1.6" and based on the maximum principle (Lemma 2.1.7).
We follow that route. If the closure of `(∂_t + Δ − λ)C_0^∞` missed some `f ∈ L_p`, the
Hahn–Banach theorem would give a real continuous linear functional `ℓ ≠ 0` on `L_p` vanishing on
`(∂_t + Δ − λ)C_0^∞`. For `ψ ∈ C_0^∞` the function `G(y) = ℓ(ψ(· + y))` is bounded and
continuous, has the derivatives `G_t(y) = ℓ(ψ_t(· + y))`, `D_i G(y) = ℓ(D_i ψ(· + y))`,
`D_i D_i G(y) = ℓ(D_i D_i ψ(· + y))`, and so `G_t + ΔG − λG = ℓ(((∂_t + Δ − λ)ψ)(· + y)) = 0`.
By Lemma 2.1.7, `G = 0`; in particular `ℓ(ψ) = G(0) = 0` for all `ψ ∈ C_0^∞`, which is dense in
`L_p`, so `ℓ = 0`. (Krylov represents `ℓ` by a function `g ∈ L_q` and works with `g * ψ`; the
function `G` above plays the role of `g * ψ` and needs no representation theorem.)
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ContDiff

variable {d : ℕ}

attribute [local instance] volume_isAddRightInvariant_prod

/-- `(∂_t + Δ − λ)` commutes with translations. -/
theorem heatOpC_translate (lam : ℝ) (ψ : ℝ × (Fin d → ℝ) → ℂ) (y : ℝ × (Fin d → ℝ)) :
    heatOpC lam (fun z => ψ (z + y)) = fun z => heatOpC lam ψ (z + y) := by
  have hx : ∀ i, dXcF (fun z => ψ (z + y)) i = fun z => dXcF ψ i (z + y) := fun i => by
    funext z
    simp only [dXcF]
    rw [fderiv_comp_add_right]
  funext z
  simp only [heatOpC, dTcF, dXXcF, hx]
  rw [fderiv_comp_add_right]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fderiv_comp_add_right]

/-- The subspace `(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` of `L_p(ℝ^{d+1})`. -/
noncomputable def heatRangeLp (d : ℕ) (lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Submodule ℂ (Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ)))) where
  carrier := {F | ∃ φ, IsTestC φ ∧ (F : ℝ × (Fin d → ℝ) → ℂ) =ᵐ[volume] heatOpC lam φ}
  zero_mem' := ⟨0, IsTestC.zero, by
    have h0 : heatOpC lam (0 : ℝ × (Fin d → ℝ) → ℂ) = 0 := by
      simpa using heatOpC_smul lam (IsTestC.zero (d := d)) 0
    rw [h0]
    exact Lp.coeFn_zero _ _ _⟩
  add_mem' := by
    rintro F G ⟨φ, hφ, hF⟩ ⟨ψ, hψ, hG⟩
    refine ⟨φ + ψ, hφ.add hψ, ?_⟩
    rw [heatOpC_add lam hφ hψ]
    filter_upwards [Lp.coeFn_add F G, hF, hG] with z h1 h2 h3
    rw [h1, Pi.add_apply, h2, h3, Pi.add_apply]
  smul_mem' := by
    rintro c F ⟨φ, hφ, hF⟩
    refine ⟨c • φ, hφ.const_smul c, ?_⟩
    rw [heatOpC_smul lam hφ c]
    filter_upwards [Lp.coeFn_smul c F, hF] with z h1 h2
    rw [h1, Pi.smul_apply, h2, Pi.smul_apply]

section Functional

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- If a real continuous linear functional `ℓ` on `L_p` (`p < ∞`) vanishes on
`(∂_t + Δ − λ)C_0^∞`, then `ℓ(ψ) = 0` for every `ψ ∈ C_0^∞`. -/
theorem lpApply_eq_zero_of_heatRange {lam : ℝ} (hlam : 0 < lam) (hp : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ)))))
    (hℓ : ∀ a ∈ heatRangeLp d lam p, ℓ a = 0) {ψ : ℝ × (Fin d → ℝ) → ℂ} (hψ : IsTestC ψ) :
    lpApply ℓ ψ = 0 := by
  have hT : ∀ y, MemLp (fun z => dTcF ψ (z + y)) p volume := fun y =>
    ((hψ.fderiv_apply dirT).translate y).memLp p volume
  have hXX : ∀ y i, MemLp (fun z => dXXcF ψ i i (z + y)) p volume := fun y i =>
    (((hψ.fderiv_apply (dirX i)).fderiv_apply (dirX i)).translate y).memLp p volume
  have h0 : ∀ y, MemLp (fun z => ψ (z + y)) p volume := fun y => (hψ.translate y).memLp p volume
  have heq : ∀ y, lpApply ℓ (fun z => dTcF ψ (z + y)) +
      ∑ i, lpApply ℓ (fun z => dXXcF ψ i i (z + y)) -
        lam * lpApply ℓ (fun z => ψ (z + y)) = 0 := fun y => by
    have hS : MemLp (fun z => ∑ i, dXXcF ψ i i (z + y)) p volume :=
      memLp_finsetSum _ fun i _ => hXX y i
    have hTS : MemLp (fun z => dTcF ψ (z + y) + ∑ i, dXXcF ψ i i (z + y)) p volume :=
      (hT y).add hS
    have hL : MemLp (fun z => (lam : ℂ) * ψ (z + y)) p volume := (h0 y).const_smul (lam : ℂ)
    have htr : (fun z => heatOpC lam ψ (z + y)) = heatOpC lam (fun z => ψ (z + y)) :=
      (heatOpC_translate lam ψ y).symm
    have hsplit : lpApply ℓ (fun z => heatOpC lam ψ (z + y)) =
        lpApply ℓ (fun z => dTcF ψ (z + y)) + ∑ i, lpApply ℓ (fun z => dXXcF ψ i i (z + y)) -
          lam * lpApply ℓ (fun z => ψ (z + y)) := by
      have e1 : (fun z => heatOpC lam ψ (z + y)) = fun z =>
          (dTcF ψ (z + y) + ∑ i, dXXcF ψ i i (z + y)) - (lam : ℂ) * ψ (z + y) := rfl
      rw [e1, lpApply_sub ℓ hTS hL, lpApply_add ℓ (hT y) hS,
        lpApply_sum ℓ Finset.univ (g := fun i z => dXXcF ψ i i (z + y)) (fun i => hXX y i),
        lpApply_ofReal_mul ℓ lam (h0 y)]
    have hH : MemLp (heatOpC lam (fun z => ψ (z + y))) p volume := by
      rw [← htr]
      exact hTS.sub hL
    rw [← hsplit, htr, lpApply_eq ℓ hH]
    exact hℓ _ ⟨_, hψ.translate y, hH.coeFn_toLp⟩
  have hG := krylov_lemma_2_1_7_eq_zero (u := fun y => lpApply ℓ (fun z => ψ (z + y)))
    (ut := fun y => lpApply ℓ (fun z => dTcF ψ (z + y)))
    (ux := fun i y => lpApply ℓ (fun z => dXcF ψ i (z + y)))
    (uxx := fun i y => lpApply ℓ (fun z => dXXcF ψ i i (z + y))) hlam
    (continuous_lpApply_translate ℓ hψ.1 hψ.2 hp) ⟨_, abs_lpApply_translate_le ℓ hψ.1 hψ.2⟩
    (fun y => hasDerivAt_lpApply_translate ℓ hψ.1 hψ.2 hp y dirT)
    (fun y i => hasDerivAt_lpApply_translate ℓ hψ.1 hψ.2 hp y (dirX i))
    (fun y i => hasDerivAt_lpApply_translate ℓ (hψ.fderiv_apply (dirX i)).1
      (hψ.fderiv_apply (dirX i)).2 hp y (dirX i)) heq 0
  simpa using hG

/-- A real continuous linear functional on `L_p` (`p < ∞`) vanishing on `C_0^∞` is zero. -/
theorem eq_zero_of_lpApply_test (hp : p ≠ ⊤)
    (ℓ : StrongDual ℝ (Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ)))))
    (hℓ : ∀ ψ, IsTestC ψ → lpApply ℓ ψ = 0) (x : Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ)))) :
    ℓ x = 0 := by
  have hD := Lp.dense_hasCompactSupport_contDiff (F := ℂ)
    (μ := (volume : Measure (ℝ × (Fin d → ℝ)))) hp
  refine closure_minimal (s := {f : Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ))) |
      ∃ g, f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}) ?_
    (isClosed_eq ℓ.continuous continuous_const) (hD x)
  rintro F ⟨g, hFg, hgc, hgs⟩
  have hgm : MemLp g p volume := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hF : F = hgm.toLp g := Lp.ext (hFg.trans hgm.coeFn_toLp.symm)
  change ℓ F = 0
  rw [hF, ← lpApply_eq ℓ hgm]
  exact hℓ g ⟨hgs, hgc⟩

/-- **Density of `(∂_t + Δ − λ)C_0^∞` in `L_p`** (closure form). -/
theorem mem_closure_heatRangeLp {lam : ℝ} (hlam : 0 < lam) (hp : p ≠ ⊤)
    (x : Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ)))) :
    x ∈ closure (heatRangeLp d lam p : Set (Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ))))) := by
  by_contra hx
  set S := ((heatRangeLp d lam p).restrictScalars ℝ).topologicalClosure with hSdef
  have hS : (S : Set (Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ))))) =
      closure (heatRangeLp d lam p : Set (Lp ℂ p (volume : Measure (ℝ × (Fin d → ℝ))))) :=
    Submodule.topologicalClosure_coe _
  obtain ⟨ℓ, u, hℓS, hux⟩ := geometric_hahn_banach_closed_point (x := x) S.convex
    (Submodule.isClosed_topologicalClosure _) (by rwa [hS])
  have hvan : ∀ a ∈ heatRangeLp d lam p, ℓ a = 0 := by
    intro a ha
    by_contra hne
    have haS : a ∈ S := Submodule.le_topologicalClosure _ ha
    have hmem : ((|u| + 1) / ℓ a) • a ∈ S := S.smul_mem _ haS
    have h1 := hℓS _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith [le_abs_self u]
  have hu : 0 < u := by simpa using hℓS 0 S.zero_mem
  have hzero := eq_zero_of_lpApply_test hp ℓ
    (fun ψ hψ => lpApply_eq_zero_of_heatRange hlam hp ℓ hvan hψ) x
  linarith

end Functional

/-- **Krylov, Theorem 2.1.6 (p. 50).** Let `λ > 0` and `p ∈ [1, ∞)`. For every
`f ∈ L_p(ℝ^{d+1})` and `ε > 0` there is `φ ∈ C_0^∞(ℝ^{d+1})` with
`‖(∂_t + Δ − λ)φ − f‖_{L_p(ℝ^{d+1})} < ε`. -/
theorem krylov_thm_2_1_6_lp (d : ℕ) {lam : ℝ} (hlam : 0 < lam) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hp' : p < ⊤) (f : ℝ × (Fin d → ℝ) → ℂ) (hf : MemLp f p volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : ℝ × (Fin d → ℝ) → ℂ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      eLpNorm (fun z => dTcF φ z + ∑ i, dXXcF φ i i z - (lam : ℂ) * φ z - f z) p volume <
        ENNReal.ofReal ε := by
  have : Fact (1 ≤ p) := ⟨hp⟩
  obtain ⟨F, ⟨φ, hφ, hF⟩, hdist⟩ :=
    Metric.mem_closure_iff.1 (mem_closure_heatRangeLp hlam hp'.ne (hf.toLp f)) ε hε
  refine ⟨φ, hφ.1, hφ.2, ?_⟩
  rw [Lp.dist_def] at hdist
  have hfin : eLpNorm (⇑(hf.toLp f) - ⇑F) p volume ≠ ⊤ :=
    ((Lp.memLp _).sub (Lp.memLp _)).eLpNorm_ne_top
  have hlt := (ENNReal.lt_ofReal_iff_toReal_lt hfin).2 hdist
  refine (le_of_eq ?_).trans_lt hlt
  rw [← eLpNorm_neg]
  refine eLpNorm_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hF] with z h1 h2
  simp only [Pi.neg_apply, Pi.sub_apply, h1, h2, heatOpC, neg_sub]

end ReactionDiffusionLib.Krylov

end
