/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04c.TestE
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Lemma2_1_7
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Normed.Lp.SmoothApprox

/-!
# Density of `(Δ − λ)C_0^∞(ℝ^d)` in `L_p(ℝ^d)`

Infrastructure for Krylov, GSM 96, Theorem 4.3.8(ii) (p. 109), whose proof refers to part (i):
"By Theorem 2.1.6 the set `(∂_t + Δ − λ)C_0^∞(ℝ^{d+1})` is dense in `𝓛_p(ℝ^{d+1})`". The
elliptic counterpart is proved here by the argument of Theorem 2.1.6
(`Internal/Ch02/Thm2_1_6p.lean`): if a real continuous linear functional `ℓ` on `L_p(ℝ^d)`
vanishes on `(Δ − λ)C_0^∞(ℝ^d)`, then for `ψ ∈ C_0^∞(ℝ^d)` the bounded function
`G(y) = ℓ(ψ(· + y))` satisfies `ΔG − λG = 0`; viewed as a `t`-independent function on
`ℝ^{d+1}` it satisfies `G_t + ΔG − λG = 0`, so `G = 0` by Lemma 2.1.7. Hence `ℓ` vanishes on
`C_0^∞(ℝ^d)`, which is dense in `L_p`, and the Hahn–Banach theorem gives the density.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04c

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal ContDiff

variable {d : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

theorem IsTestE.memLp_lapE {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) (lam : ℝ) (p : ℝ≥0∞) :
    MemLp (lapE lam φ) p volume :=
  (memLp_finsetSum Finset.univ fun i _ => (hφ.test_dEE i i).memLp p).sub
    ((hφ.memLp p).const_mul _)

/-- The set `(Δ − λ)C_0^∞(ℝ^d)` in `L_p(ℝ^d)`. -/
def lapSet (d : ℕ) (lam : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] : Set (LpE d p) :=
  {F | ∃ φ, IsTestE φ ∧ (F : (Fin d → ℝ) → ℂ) =ᵐ[volume] lapE lam φ}

/-- If `ℓ` vanishes on `(Δ − λ)C_0^∞(ℝ^d)`, then `ℓ(ψ) = 0` for every `ψ ∈ C_0^∞(ℝ^d)`. -/
theorem lpApplyE_eq_zero_of_lap {lam : ℝ} (hlam : 0 < lam) (hp : p ≠ ⊤)
    (ℓ : StrongDual ℝ (LpE d p)) (hℓ : ∀ φ, IsTestE φ → lpApply ℓ (lapE lam φ) = 0)
    {ψ : (Fin d → ℝ) → ℂ} (hψ : IsTestE ψ) : lpApply ℓ ψ = 0 := by
  set G : (Fin d → ℝ) → ℝ := fun y => lpApply ℓ (fun z => ψ (z + y))
  have heq : ∀ y, ∑ i, lpApply ℓ (fun z => dEE ψ i i (z + y)) - lam * G y = 0 := fun y => by
    have hXX : ∀ i, MemLp (fun z => dEE ψ i i (z + y)) p volume := fun i =>
      ((hψ.test_dEE i i).translate y).memLp p
    have h0 : MemLp (fun z => ψ (z + y)) p volume := (hψ.translate y).memLp p
    have hS : MemLp (fun z => ∑ i, dEE ψ i i (z + y)) p volume :=
      memLp_finsetSum _ fun i _ => hXX i
    have e : (fun z => lapE lam ψ (z + y)) =
        fun z => (∑ i, dEE ψ i i (z + y)) - (lam : ℂ) * ψ (z + y) := rfl
    have h1 := hℓ _ (hψ.translate y)
    rw [lapE_translate, e, lpApply_sub ℓ hS (h0.const_mul _), lpApply_ofReal_mul ℓ lam h0,
      lpApply_sum ℓ Finset.univ (g := fun i z => dEE ψ i i (z + y)) hXX] at h1
    exact h1
  have hG := krylov_lemma_2_1_7_eq_zero (u := fun z => G z.2) (ut := fun _ => 0)
    (ux := fun i z => lpApply ℓ (fun w => dE ψ i (w + z.2)))
    (uxx := fun i z => lpApply ℓ (fun w => dEE ψ i i (w + z.2))) hlam
    ((continuous_lpApply_translate ℓ hψ.1 hψ.2 hp).comp continuous_snd)
    ⟨_, fun z => abs_lpApply_translate_le ℓ hψ.1 hψ.2 z.2⟩
    (fun z => by
      have e : (fun s : ℝ => G ((z + s • dirT).2)) = fun _ => G z.2 := by
        funext s
        simp [dirT]
      exact e ▸ hasDerivAt_const _ _)
    (fun z i => by
      have e : (fun s : ℝ => G ((z + s • dirX i).2)) =
          fun s => lpApply ℓ (fun w => ψ (w + (z.2 + s • eX i))) := by
        funext s
        simp [G, dirX, eX]
      rw [e]
      exact hasDerivAt_lpApply_translate ℓ hψ.1 hψ.2 hp z.2 (eX i))
    (fun z i => by
      have e : (fun s : ℝ => lpApply ℓ (fun w => dE ψ i (w + (z + s • dirX i).2))) =
          fun s => lpApply ℓ (fun w => dE ψ i (w + (z.2 + s • eX i))) := by
        funext s
        simp [dirX, eX]
      rw [e]
      exact hasDerivAt_lpApply_translate ℓ (hψ.test_dE i).1 (hψ.test_dE i).2 hp z.2 (eX i))
    (fun z => by simpa using heq z.2) (0, 0)
  simpa [G] using hG

/-- A real continuous linear functional on `L_p(ℝ^d)` (`p < ∞`) vanishing on `C_0^∞` is zero. -/
theorem eq_zero_of_lpApplyE_test (hp : p ≠ ⊤) (ℓ : StrongDual ℝ (LpE d p))
    (hℓ : ∀ ψ, IsTestE ψ → lpApply ℓ ψ = 0) (x : LpE d p) : ℓ x = 0 := by
  have hD := Lp.dense_hasCompactSupport_contDiff (F := ℂ)
    (μ := (volume : Measure (Fin d → ℝ))) hp
  refine closure_minimal (s := {f : LpE d p |
      ∃ g, f =ᵐ[volume] g ∧ HasCompactSupport g ∧ ContDiff ℝ ∞ g}) ?_
    (isClosed_eq ℓ.continuous continuous_const) (hD x)
  rintro F ⟨g, hFg, hgc, hgs⟩
  have hgm : MemLp g p volume := hgs.continuous.memLp_of_hasCompactSupport hgc
  have hF : F = hgm.toLp g := Lp.ext (hFg.trans hgm.coeFn_toLp.symm)
  change ℓ F = 0
  rw [hF, ← lpApply_eq ℓ hgm]
  exact hℓ g ⟨hgs, hgc⟩

/-- **Density of `(Δ − λ)C_0^∞(ℝ^d)` in `L_p(ℝ^d)`** (closure of the real span). -/
theorem mem_closure_span_lapSet {lam : ℝ} (hlam : 0 < lam) (hp : p ≠ ⊤) (x : LpE d p) :
    x ∈ closure (Submodule.span ℝ (lapSet d lam p) : Set (LpE d p)) := by
  by_contra hx
  set S := (Submodule.span ℝ (lapSet d lam p)).topologicalClosure with hSdef
  have hS : (S : Set (LpE d p)) = closure (Submodule.span ℝ (lapSet d lam p) : Set (LpE d p)) :=
    Submodule.topologicalClosure_coe _
  obtain ⟨ℓ, u, hℓS, hux⟩ := geometric_hahn_banach_closed_point (x := x) S.convex
    (Submodule.isClosed_topologicalClosure _) (by rwa [hS])
  have hvan : ∀ a ∈ S, ℓ a = 0 := by
    intro a haS
    by_contra hne
    have hmem : ((|u| + 1) / ℓ a) • a ∈ S := S.smul_mem _ haS
    have h1 := hℓS _ hmem
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at h1
    linarith [le_abs_self u]
  have hu : 0 < u := by simpa using hℓS 0 S.zero_mem
  have hlap : ∀ φ, IsTestE φ → lpApply ℓ (lapE lam φ) = 0 := fun φ hφ => by
    have hm := hφ.memLp_lapE lam p
    rw [lpApply_eq ℓ hm]
    exact hvan _ (Submodule.le_topologicalClosure _
      (Submodule.subset_span ⟨φ, hφ, hm.coeFn_toLp⟩))
  have hzero := eq_zero_of_lpApplyE_test hp ℓ
    (fun ψ hψ => lpApplyE_eq_zero_of_lap hlam hp ℓ hlap hψ) x
  linarith

/-! ### Test functions as elements of `W^2_p(ℝ^d)` -/

/-- A test function `φ ∈ C_0^∞(ℝ^d)` as an element of `W^2_p(ℝ^d)`. -/
noncomputable def testElemE {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) : ESub d p :=
  ⟨((hφ.memLp p).toLp φ, fun i => ((hφ.test_dE i).memLp p).toLp _,
    fun i j => ((hφ.test_dEE i j).memLp p).toLp _),
    isW2pSobolev_congr_ae (hφ.isW2pSobolev p) (MemLp.coeFn_toLp (hφ.memLp p)).symm
      (fun i => (MemLp.coeFn_toLp ((hφ.test_dE i).memLp p)).symm)
      (fun i j => (MemLp.coeFn_toLp ((hφ.test_dEE i j).memLp p)).symm)⟩

theorem constOp_one (uxx : Fin d → Fin d → (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    constOp (1 : Matrix (Fin d) (Fin d) ℝ) uxx x = ∑ i, uxx i i x := by
  simp [constOp, Matrix.one_apply, apply_ite (fun x : ℝ => (x : ℂ)), ite_mul]

theorem coeFn_opE_testElemE (lam : ℝ) {φ : (Fin d → ℝ) → ℂ} (hφ : IsTestE φ) :
    ⇑(opE (p := p) 1 lam (testElemE hφ)) =ᵐ[volume] lapE lam φ := by
  have h3 := ae_all_iff.2 fun i => MemLp.coeFn_toLp ((hφ.test_dEE i i).memLp p)
  filter_upwards [coeFn_opLE (p := p) 1 lam (testElemE hφ).1,
    MemLp.coeFn_toLp (hφ.memLp p), h3] with z h1 h2 h3
  simp only [opE, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
  rw [h1]
  simp only [ellExpr, constOp_one, testElemE]
  rw [h2]
  simp only [lapE, h3]

/-- **`(Δ − λ)` has dense range on `W^2_p(ℝ^d)`.** -/
theorem denseRange_opE_one {lam : ℝ} (hlam : 0 < lam) (hp : p ≠ ⊤) :
    DenseRange (opE (d := d) (p := p) 1 lam) := by
  intro x
  have hsub : (Submodule.span ℝ (lapSet d lam p) : Set (LpE d p)) ⊆
      Set.range (opE (d := d) (p := p) 1 lam) := by
    have hle : Submodule.span ℝ (lapSet d lam p) ≤
        LinearMap.range (opE (d := d) (p := p) 1 lam : ESub d p →ₗ[ℝ] LpE d p) := by
      refine Submodule.span_le.2 fun F ⟨φ, hφ, hF⟩ => ⟨testElemE hφ, ?_⟩
      exact Lp.ext ((coeFn_opE_testElemE lam hφ).trans hF.symm)
    intro F hF
    obtain ⟨y, hy⟩ := hle hF
    exact ⟨y, hy⟩
  exact closure_mono hsub (mem_closure_span_lapSet hlam hp x)

end ReactionDiffusionLib.Krylov.Ch04c

end
