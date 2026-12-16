/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.ChartFlat
import TauCeti.MeasureTheory.Function.Jacobian
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension across one boundary chart (internal)

For a boundary chart `(U, V, Φ, Ψ)` of an open set `Ω ⊆ ℝⁿ` and a smooth cut-off `φ` with compact
support in `U`, every `u ∈ W^{2,1}_p(Ω × ℝ)` whose `L¹` and `L^p` norms (with those of its
derivatives) are finite gives a function `E ∈ W^{2,1}_p(ℝⁿ × ℝ)` with `E = φ u` on `Ω × ℝ` and
`‖E‖ ≤ K ‖u‖` for the sums of the `L^p` norms of all derivatives, `K` depending only on the
chart, on `φ` and on `p` (`BdryChart.exists_chartExtension`).

Construction: cut off and flatten (`BdryChart.flat`), reflect across `{y_k = 0}` by the
second-order reflection (`W21Fam.reflect`, `IsW21pSobolev.reflectSpace`), transport back by
`(x, t) ↦ (Φ x, t)`, multiply by a cut-off `ζ` equal to one on the support of `φ` with compact
support in `U`, and extend by zero.

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* See also R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

namespace W21Fam

/-- A family multiplied by `ζ` vanishes off the support of `ζ`. -/
theorem smulSpace_eq_zero {ζ : 𝔼 → ℝ} (f : W21Fam n) {z : 𝕏} (hz : z.1 ∉ tsupport ζ) :
    (f.smulSpace ζ).u z = 0 ∧ (f.smulSpace ζ).ut z = 0 ∧ (∀ i, (f.smulSpace ζ).ux i z = 0) ∧
      ∀ i j, (f.smulSpace ζ).uxx i j z = 0 := by
  have h0 : ζ z.1 = 0 := image_eq_zero_of_notMem_tsupport hz
  have h1 : ∀ i, sd ζ i z.1 = 0 := sd_eq_zero_of_notMem_tsupport hz
  have h2 : ∀ i j, sd (sd ζ i) j z.1 = 0 := sd_sd_eq_zero_of_notMem_tsupport hz
  simp [smulSpace, h0, h1, h2]

theorem memLp_of_fnorm_lt_top {q : ℝ≥0∞} {μ : Measure 𝕏} {f : W21Fam n}
    (h : f.fnorm q μ < ⊤) :
    MemLp f.u q μ ∧ MemLp f.ut q μ ∧ (∀ i, MemLp (f.ux i) q μ) ∧ ∀ i j, MemLp (f.uxx i j) q μ :=
  ⟨(eLpNorm_u_le_fnorm q μ f).trans_lt h, (eLpNorm_ut_le_fnorm q μ f).trans_lt h,
    fun i => (eLpNorm_ux_le_fnorm q μ f i).trans_lt h,
    fun i j => (eLpNorm_uxx_le_fnorm q μ f i j).trans_lt h⟩

end W21Fam

namespace BdryChart

variable {Ω : Set (EuclideanSpace ℝ (Fin n))} {k : Fin n} (C : BdryChart Ω k)

/-- Transport back by `Φ`, cut off by `ζ`, extend by zero. -/
def back (ζ : 𝔼 → ℝ) (R : W21Fam n) : W21Fam n :=
  ((R.comp C.Φ).smulSpace ζ).indicator (tsupport ζ ×ˢ (univ : Set ℝ))

variable {C}

theorem isWeak_back {ζ : 𝔼 → ℝ} (hζ : ContDiff ℝ 2 ζ) (hζU : tsupport ζ ⊆ C.U) {R : W21Fam n}
    (hR : R.IsWeak ⟨interior univ, isOpen_interior⟩) : (C.back ζ R).IsWeak ⊤ := by
  have hR' : R.IsWeak ⟨univ ×ˢ (univ : Set ℝ), isOpen_univ.prod isOpen_univ⟩ :=
    IsW21Weak.mono hR (fun z _ => by simp)
  have he0 := hR'.comp C.isOpen_U isOpen_univ C.contDiffOn_Φ C.injOn_Φ
    (fun x hx => C.det_Φ_ne_zero hx) (mapsTo_univ _ _)
  have he1 := he0.smulSpace C.isOpen_U (fun z hz => hz.1) hζ.contDiffOn
  set O₁ : Opens 𝕏 := ⟨C.U ×ˢ (univ : Set ℝ), C.isOpen_U.prod isOpen_univ⟩
  set O₂ : Opens 𝕏 := ⟨(tsupport ζ)ᶜ ×ˢ (univ : Set ℝ),
    (isClosed_tsupport ζ).isOpen_compl.prod isOpen_univ⟩
  have h1 : (C.back ζ R).IsWeak O₁ := by
    have heq : ∀ (a : 𝕏 → ℂ), (∀ z : 𝕏, z.1 ∉ tsupport ζ → a z = 0) →
        ∀ z ∈ (O₁ : Set 𝕏), a z = (tsupport ζ ×ˢ (univ : Set ℝ)).indicator a z :=
      fun a ha z _ => by
        by_cases hK : z.1 ∈ tsupport ζ
        · rw [indicator_of_mem (show z ∈ tsupport ζ ×ˢ (univ : Set ℝ) from ⟨hK, trivial⟩)]
        · rw [indicator_of_notMem (fun hm : z ∈ tsupport ζ ×ˢ (univ : Set ℝ) => hK hm.1),
            ha z hK]
    have hz := fun (z : 𝕏) (hz : z.1 ∉ tsupport ζ) => W21Fam.smulSpace_eq_zero (R.comp C.Φ) hz
    exact he1.congr (heq _ fun z h => (hz z h).1) (heq _ fun z h => (hz z h).2.1)
      (fun i => heq _ fun z h => (hz z h).2.2.1 i) (fun i j => heq _ fun z h => (hz z h).2.2.2 i j)
  have h2 : (C.back ζ R).IsWeak O₂ := by
    have hz : ∀ (a : 𝕏 → ℂ), ∀ z ∈ (O₂ : Set 𝕏),
        (tsupport ζ ×ˢ (univ : Set ℝ)).indicator a z = 0 := fun a z hz =>
      indicator_of_notMem (fun hm : z ∈ tsupport ζ ×ˢ (univ : Set ℝ) => hz.1 hm.1) a
    exact W21Fam.isWeak_of_eq_zero (hz _) (hz _) (fun i => hz _) (fun i j => hz _)
  have hO : (⊤ : Opens 𝕏) = O₁ ⊔ O₂ := by
    refine le_antisymm (fun z _ => ?_) le_top
    change z ∈ ((O₁ ⊔ O₂ : Opens 𝕏) : Set 𝕏)
    rw [Opens.coe_sup]
    by_cases hK : z.1 ∈ tsupport ζ
    · exact Or.inl ⟨hζU hK, trivial⟩
    · exact Or.inr ⟨hK, trivial⟩
  rw [hO]
  exact h1.sup h2

/-- The value of the extension on `Ω × ℝ`. -/
theorem back_reflect_flat_u {φ ζ : 𝔼 → ℝ} (hφU : tsupport φ ⊆ C.U)
    (hζU : tsupport ζ ⊆ C.U) (hζφ : ∀ x ∈ tsupport φ, ζ x = 1) (f : W21Fam n) {z : 𝕏}
    (hz : z.1 ∈ Ω) :
    (C.back ζ ((C.flat φ f).reflect k)).u z = φ z.1 • f.u z := by
  by_cases hφz : z.1 ∈ tsupport φ
  · have hU : z.1 ∈ C.U := hφU hφz
    have hpos : 0 < C.Φ z.1 k := (C.mem_iff _ hU).1 hz
    have hmem : z ∈ tsupport ζ ×ˢ (univ : Set ℝ) :=
      ⟨subset_closure (by rw [Function.mem_support, hζφ _ hφz]; exact one_ne_zero), trivial⟩
    have hhalf : spaceMap C.Φ z ∈ spaceHalf k := by
      change 0 < sL k (spaceMap C.Φ z); simpa [sL_apply, spaceMap] using hpos
    have hflat : spaceMap C.Φ z ∈ C.flatSupp φ ×ˢ (univ : Set ℝ) :=
      ⟨⟨⟨z.1, hφz, rfl⟩, C.mapsTo_Φ hU, hpos⟩, trivial⟩
    simp only [back, W21Fam.indicator, indicator_of_mem hmem, W21Fam.smulSpace, W21Fam.comp,
      W21Fam.reflect, reflS, hζφ _ hφz, one_smul]
    rw [hrefl_of_nonneg _ _ _ (le_of_lt hhalf), indicator_of_mem hhalf, flat]
    dsimp only [W21Fam.indicator]
    rw [indicator_of_mem hflat]
    simp only [W21Fam.comp, W21Fam.smulSpace, spaceMap, C.left_inv hU]
  · have h0 : φ z.1 = 0 := image_eq_zero_of_notMem_tsupport hφz
    rw [h0, zero_smul]
    by_cases hζz : z.1 ∈ tsupport ζ
    · have hU : z.1 ∈ C.U := hζU hζz
      have hpos : 0 < C.Φ z.1 k := (C.mem_iff _ hU).1 hz
      have hhalf : spaceMap C.Φ z ∈ spaceHalf k := by
        change 0 < sL k (spaceMap C.Φ z); simpa [sL_apply, spaceMap] using hpos
      have hflat : spaceMap C.Φ z ∉ C.flatSupp φ ×ˢ (univ : Set ℝ) := by
        rintro ⟨⟨⟨x, hx, hxz⟩, -⟩, -⟩
        exact hφz (C.injOn_Φ (hφU hx) hU hxz ▸ hx)
      simp only [back, W21Fam.indicator, indicator_of_mem (show z ∈ tsupport ζ ×ˢ
        (univ : Set ℝ) from ⟨hζz, trivial⟩), W21Fam.smulSpace, W21Fam.comp, W21Fam.reflect,
        reflS]
      rw [hrefl_of_nonneg _ _ _ (le_of_lt hhalf), indicator_of_mem hhalf, flat]
      dsimp only [W21Fam.indicator]
      rw [indicator_of_notMem hflat, smul_zero]
    · simp only [back, W21Fam.indicator]
      exact indicator_of_notMem (fun hm : z ∈ tsupport ζ ×ˢ (univ : Set ℝ) => hζz hm.1) _

/-- **Extension across one boundary chart.** -/
theorem exists_chartExtension (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 ≤ p) {φ : 𝔼 → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hφc : HasCompactSupport φ) (hφU : tsupport φ ⊆ C.U) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : W21Fam n,
      f.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩ.prod isOpen_univ⟩ →
      f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      f.fnorm 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      ∃ E : W21Fam n, IsW21pSobolev p univ E.u E.ut E.ux E.uxx ∧
        (∀ z : 𝕏, z.1 ∈ Ω → E.u z = φ z.1 • f.u z) ∧
        E.fnorm (ENNReal.ofReal p) volume ≤
          K * f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) := by
  -- the second cut-off `ζ`
  obtain ⟨W, hWo, hKW, hWU, hWc⟩ :=
    exists_open_between_and_isCompact_closure hφc C.isOpen_U hφU
  obtain ⟨ζ, hζ, -, hζsupp, hζ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := 2) hWo (isClosed_tsupport φ) hKW
  have hζt : tsupport ζ = closure W := by rw [tsupport, hζsupp]
  have hζU : tsupport ζ ⊆ C.U := hζt ▸ hWU
  have hζc : HasCompactSupport ζ := by
    change IsCompact (tsupport ζ); rw [hζt]; exact hWc
  have hζφ : ∀ x ∈ tsupport φ, ζ x = 1 := fun x hx => (hζ1 x).1 hx
  obtain ⟨Mζ, g0, g1, g2⟩ := exists_bound_cutoff hζ hζc
  -- the flattening constant
  obtain ⟨Kf, hKf, hflat⟩ := exists_fnorm_flat_le (C := C) hφ hφc hφU
  -- bounds for `Φ` on `tsupport ζ`
  set Kζ := tsupport ζ
  have hKζ : IsCompact Kζ := hζc
  have hjac : ∀ a i, ContDiffOn ℝ 1 (jac C.Φ a i) C.U := fun a i =>
    contDiffOn_sd C.isOpen_U (contDiffOn_component C.contDiffOn_Φ i) a
  obtain ⟨MΦ, hMΦ⟩ := exists_bound_of_isCompact
    (ι := (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n)) hKζ
    (a := fun s => match s with
      | Sum.inl ai => jac C.Φ ai.1 ai.2
      | Sum.inr ail => sd (jac C.Φ ail.1 ail.2.1) ail.2.2)
    (fun s => match s with
      | Sum.inl ai => (hjac ai.1 ai.2).continuousOn.mono hζU
      | Sum.inr ail => ((((hjac ail.1 ail.2.1).continuousOn_fderiv_of_isOpen C.isOpen_U
          le_rfl).clm_apply continuousOn_const)).mono hζU)
  obtain ⟨c, -, hc, hcK, -⟩ := exists_det_bounds_of_isCompact C.isOpen_U
    (C.contDiffOn_Φ.of_le (by norm_num)) hKζ hζU fun x hx => C.det_Φ_ne_zero (hζU hx)
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  set KΦ : ℝ≥0∞ := 1 + n * MΦ + n * (n * (MΦ * MΦ) + MΦ)
  set D : ℝ≥0∞ := (ENNReal.ofReal c)⁻¹ ^ (1 / q).toReal
  set N := W21Fam.ncomp n
  have hN : N ≠ ⊤ := W21Fam.ncomp_ne_top n
  have hD : D ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
    (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 hc).ne')
  have hKΦ : KΦ ≠ ⊤ := by simp only [KΦ]; finiteness
  have hRC : ∀ a, W21Fam.reflC q a ≠ ⊤ := fun a =>
    ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun j _ =>
      ENNReal.mul_ne_top eNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        ENNReal.ofReal_ne_top)⟩
  have hR : W21Fam.reflR q ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hRC 0, hRC 1⟩, hRC 2⟩
  refine ⟨N * (4 * Mζ) * (N * (KΦ * D)) * (N * W21Fam.reflR q) * Kf q, ?_,
    fun f hf hfq hf1 => ?_⟩
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top hN (ENNReal.mul_ne_top (by norm_num) ENNReal.coe_ne_top))
      (ENNReal.mul_ne_top hN (ENNReal.mul_ne_top hKΦ hD)))
      (ENNReal.mul_ne_top hN hR)) (hKf q)
  set F := f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ)))
  have hfA : f.AEMeas (volume.restrict (Ω ×ˢ (univ : Set ℝ))) :=
    W21Fam.aemeas_of_fnorm_ne_top hfq.ne
  -- the flattened family
  set h := C.flat φ f
  have hhq : h.fnorm q (volume.restrict (spaceHalf k)) ≤ Kf q * F := hflat q hq1 f hfA
  have hhq' : h.fnorm q (volume.restrict (spaceHalf k)) < ⊤ :=
    hhq.trans_lt (ENNReal.mul_lt_top (hKf q).lt_top hfq)
  have hh1 : h.fnorm 1 (volume.restrict (spaceHalf k)) < ⊤ :=
    (hflat 1 le_rfl f hfA).trans_lt (ENNReal.mul_lt_top (hKf 1).lt_top hf1)
  have hhw := isWeak_flat (C := C) hΩ hφ hφc hφU hf
  have hint : (⟨interior (spaceHalf k), isOpen_interior⟩ : Opens 𝕏) =
      ⟨spaceHalf k, isOpen_spaceHalf k⟩ := Opens.ext (isOpen_spaceHalf k).interior_eq
  obtain ⟨m1, m2, m3, m4⟩ := W21Fam.memLp_of_fnorm_lt_top hhq'
  obtain ⟨i1, i2, i3, i4⟩ := W21Fam.memLp_of_fnorm_lt_top hh1
  have hS : IsW21pSobolev p (spaceHalf k) h.u h.ut h.ux h.uxx := by
    refine ⟨m1, m3, m4, m2, ?_⟩
    rw [hint]
    exact hhw
  have hRS := IsW21pSobolev.reflectSpace hp k hS (memLp_one_iff_integrable.1 i1)
    (memLp_one_iff_integrable.1 i2) (fun i => memLp_one_iff_integrable.1 (i3 i))
    (fun i j => memLp_one_iff_integrable.1 (i4 i j))
  set R := h.reflect k
  have hRw : R.IsWeak ⟨interior univ, isOpen_interior⟩ := hRS.isW21Weak
  -- bounds
  have hRq : R.fnorm q volume ≤ N * (W21Fam.reflR q * h.fnorm q (volume.restrict (spaceHalf k))) :=
    W21Fam.fnorm_reflect_le k hq1 hqt (W21Fam.aemeas_of_fnorm_ne_top hhq'.ne)
  have hRq' : R.fnorm q volume < ⊤ :=
    hRq.trans_lt (ENNReal.mul_lt_top hN.lt_top (ENNReal.mul_lt_top hR.lt_top hhq'))
  have he0 := W21Fam.fnorm_comp_le C.isOpen_U (isClosed_tsupport ζ).measurableSet hζU
    C.contDiffOn_Φ C.injOn_Φ hc hcK (M := MΦ) (fun x hx a i => hMΦ (Sum.inl (a, i)) x hx)
    (fun x hx a i l => hMΦ (Sum.inr (a, i, l)) x hx) hq1
    ((W21Fam.aemeas_of_fnorm_ne_top hRq'.ne).mono Measure.restrict_le_self)
  have he0' : (R.comp C.Φ).fnorm q (volume.restrict (Kζ ×ˢ (univ : Set ℝ))) < ⊤ :=
    he0.trans_lt (ENNReal.mul_lt_top hN.lt_top (ENNReal.mul_lt_top hKΦ.lt_top
      (ENNReal.mul_lt_top hD.lt_top ((W21Fam.fnorm_mono_measure R q
        Measure.restrict_le_self).trans_lt hRq'))))
  have he1 := W21Fam.fnorm_smulSpace_le hq1 (W21Fam.aemeas_of_fnorm_ne_top he0'.ne) hζ g0 g1 g2
  refine ⟨C.back ζ R, ?_, fun z hz => back_reflect_flat_u hφU hζU hζφ f hz, ?_⟩
  · have hE : (C.back ζ R).fnorm q volume < ⊤ := by
      rw [back, W21Fam.fnorm_indicator ((isClosed_tsupport ζ).measurableSet.prod
        MeasurableSet.univ)]
      exact he1.trans_lt (ENNReal.mul_lt_top hN.lt_top (ENNReal.mul_lt_top (by finiteness)
        (ENNReal.mul_lt_top ENNReal.coe_lt_top he0')))
    obtain ⟨n1, n2, n3, n4⟩ := W21Fam.memLp_of_fnorm_lt_top hE
    refine ⟨by rw [Measure.restrict_univ]; exact n1, by rw [Measure.restrict_univ]; exact n3,
      by rw [Measure.restrict_univ]; exact n4, by rw [Measure.restrict_univ]; exact n2, ?_⟩
    rw [opens_interior_univ]
    exact isWeak_back hζ hζU hRw
  · rw [back, W21Fam.fnorm_indicator ((isClosed_tsupport ζ).measurableSet.prod
      MeasurableSet.univ)]
    calc _ ≤ N * (4 * (Mζ * (R.comp C.Φ).fnorm q (volume.restrict (Kζ ×ˢ (univ : Set ℝ))))) :=
          he1
      _ ≤ N * (4 * (Mζ * (N * (KΦ * (D * R.fnorm q volume))))) := by
          have hm := W21Fam.fnorm_mono_measure R q
            (Measure.restrict_le_self (μ := (volume : Measure 𝕏))
              (s := (C.Φ '' Kζ) ×ˢ (univ : Set ℝ)))
          gcongr
          exact he0.trans (by gcongr)
      _ ≤ N * (4 * (Mζ * (N * (KΦ * (D * (N * (W21Fam.reflR q * (Kf q * F)))))))) := by
          gcongr
          exact hRq.trans (by gcongr)
      _ = _ := by ring

end BdryChart

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
