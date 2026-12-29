/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.KrylovToChen
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution
import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Cylinder

/-!
# Krylov solutions are Lam–Lou strong solutions (internal)

The sealed oblique parabolic theory gives a complex-valued `u ∈ W^{1,2}_q((0, T) × Ω)` (Krylov's
class, time first) with `u_t = a^{ij} D_{ij} u + b^i D_i u + c u + f` a.e. With real coefficients,
the real part of `u` in space-first coordinates is a strong solution of
`u_t − a^{ij} D_{ij} u − b^i D_i u − c u = Re f` in `Ω × (0, T]` in the sense of
`LamLou.IsParabolicStrongSolution q` (Chen's `W^{2,1}_q` on the whole cylinder), as required by
the statement draft for Lam–Lou, §2.1 (strong solutions in `∩_{q > 1} W^{2,1}_q(Ω_T)`).

## Main statements

* `IsW21pSobolev.re`: the real part of a `W^{2,1}_p` tuple.
* `isParabolicStrongSolution_of_krylov`: the bridge for the equation.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Evol

open MeasureTheory Set Filter Topology TauCeti ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal

variable {n : ℕ}

/-- `z ↦ (Re z : ℂ)` as a real continuous linear map. -/
def reC : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

@[simp] theorem reC_apply (z : ℂ) : reC z = (z.re : ℂ) := rfl

theorem memLp_reC {α : Type*} [MeasurableSpace α] {μ : Measure α} {p : ℝ≥0∞} {f : α → ℂ}
    (hf : MemLp f p μ) : MemLp (fun x => ((f x).re : ℂ)) p μ :=
  hf.mono (reC.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by simpa using Complex.abs_re_le_norm (f x))

/-- **Real part of a `W^{2,1}_p` tuple.** If `u ∈ W^{2,1}_p(Q)` (Chen, complex valued) with
derivatives `ut, ux, uxx`, then `Re u ∈ W^{2,1}_p(Q)` with derivatives `Re ut, Re ux, Re uxx`. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.re {p : ℝ}
    {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)} {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ}
    (h : IsW21pSobolev p Q u ut ux uxx) :
    IsW21pSobolev p Q (fun X => ((u X).re : ℂ)) (fun X => ((ut X).re : ℂ))
      (fun i X => ((ux i X).re : ℂ)) (fun i j X => ((uxx i j X).re : ℂ)) := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  exact ⟨memLp_reC hu, fun i => memLp_reC (hux i), fun i j => memLp_reC (huxx i j),
    memLp_reC hut, fun i => (hdu i).clm_comp reC, fun i j => (hdux i j).clm_comp reC,
    hdt.clm_comp reC⟩

/-- `Ω × (0, T]` and the space-first preimage of Krylov's cylinder carry the same restricted
measure. -/
theorem restrict_prod_Ioc_eq {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (T : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin n) × ℝ)).restrict (Ω ×ˢ Ioc 0 T) =
      volume.restrict (toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})) := by
  rw [← Bounded.restrict_interior_prod_Ioc hΩ, Bounded.interior_prod_Ioc hΩ,
    preimage_toTimeFirst_cyl]

/-- **Krylov solution ⇒ Lam–Lou strong solution.** Let `Ω` be open and bounded, `1 ≤ q`, and
`u ∈ W^{1,2}_q((0, T) × Ω)` (Krylov) satisfy
`u_t = a_K^{ij} D_{ij} u + b_K^i D_i u + c_K u + F` a.e., with real coefficients `a_K, b_K, c_K`
which agree on the cylinder with the space-first coefficients `a, b, c`. Then `Re u` (space first)
is a strong solution of `u_t − a^{ij} D_{ij} u − b^i D_i u − c u = Re F` in `Ω × (0, T]`
(`LamLou.IsParabolicStrongSolution q`). -/
theorem isParabolicStrongSolution_of_krylov {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω) {q : ℝ} (hq : 1 ≤ q) {T : ℝ}
    {aK : ℝ × (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ} {bK : Fin n → ℝ × (Fin n → ℝ) → ℝ}
    {cK : ℝ × (Fin n → ℝ) → ℝ} {F : ℝ × (Fin n → ℝ) → ℂ}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (ha : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i j, aK (toTimeFirst X) i j = a X i j)
    (hb : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ i, bK i (toTimeFirst X) = b X i)
    (hc : ∀ X ∈ Ω ×ˢ Ioo 0 T, cK (toTimeFirst X) = c X)
    {u ut : ℝ × (Fin n → ℝ) → ℂ} {ux : Fin n → ℝ × (Fin n → ℝ) → ℂ}
    {uxx : Fin n → Fin n → ℝ × (Fin n → ℝ) → ℂ}
    (h : IsW12pSobolev (ENNReal.ofReal q) (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T}) u ut ux
      uxx)
    (hpde : ∀ᵐ z ∂(volume.restrict (parabolicCyl Ω (0 : ℝ) ∩ {z | z.1 < T})),
      ut z = ∑ i, ∑ j, (aK z i j : ℂ) * uxx i j z + ∑ i, (bK i z : ℂ) * ux i z +
        (cK z : ℂ) * u z + F z) :
    IsParabolicStrongSolution q (Ω ×ˢ Ioc 0 T) a b c (fun X => (F (toTimeFirst X)).re)
      (fun X => (u (toTimeFirst X)).re) := by
  have hQ := measurableSet_cyl hΩ T (n := n)
  refine ⟨fun X => (ut (toTimeFirst X)).re, fun i X => (ux i (toTimeFirst X)).re,
    fun i j X => (uxx i j (toTimeFirst X)).re,
    (isW21pSobolev_of_isW12pSobolev_cyl hΩ hΩb hq h).re, ?_⟩
  rw [restrict_prod_Ioc_eq hΩ T]
  have hpull := (measurePreserving_toTimeFirst_restrict hQ).quasiMeasurePreserving.ae hpde
  filter_upwards [hpull, ae_restrict_mem (measurableSet_cyl hΩ T |>.preimage
    continuous_toTimeFirst.measurable)] with X hX hXU
  rw [preimage_toTimeFirst_cyl] at hXU
  have hre := congrArg Complex.re hX
  simp only [Complex.add_re, Complex.re_sum, Complex.re_ofReal_mul] at hre
  simp only [← ha X hXU, ← hb X hXU, ← hc X hXU]
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Evol

end

end
