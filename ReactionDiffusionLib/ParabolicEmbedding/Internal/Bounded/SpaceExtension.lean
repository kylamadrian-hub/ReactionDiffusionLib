/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.ChartExtension
public import PaperLib.Analysis.EllipticPDE.TubularProjection
import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.Cover

/-!
# Extension in space of `W^{2,1}_p(Ω × ℝ)` for a bounded `C²` domain (internal)

For a bounded `C²` domain `Ω ⊆ ℝⁿ` (`EllipticPDE.IsC2Domain`) and `1 ≤ p < ∞`, every
`u ∈ W^{2,1}_p(Ω × ℝ)` (Chen's weak class) whose `L¹` and `L^p` norms with those of its
derivatives are finite extends to `E ∈ W^{2,1}_p(ℝⁿ × ℝ)` with `E = u` on `Ω × ℝ` and
`‖E‖ ≤ K ‖u‖` for the sums of the `L^p` norms of the derivatives, `K` depending only on `Ω`,
`n` and `p` (`exists_spaceExtension`).

Construction: a finite cover of the compact boundary by charts of the domain, a smooth partition
of unity `η₀ + ∑ⱼ ηⱼ = 1` on `closure Ω` subordinate to `Ω` and the charts
(`ReactionDiffusionLib.ParabolicOblique.Flatten.exists_flat_partition`), the chart extensions of
`ηⱼ u`
(`BdryChart.exists_chartExtension`), the zero extension of `η₀ u`, and their sum.

## References

* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
* See also R. A. Adams, J. J. F. Fournier, *Sobolev Spaces*, 2nd ed., Academic Press, 2003.
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1.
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

/-- A spatial cut-off with compact support in `A`, extended by zero, keeps the weak
derivatives on the whole space. -/
theorem IsWeak.smulSpace_indicator {A : Set 𝔼} (hA : IsOpen A) {f : W21Fam n}
    (hf : f.IsWeak ⟨A ×ˢ (univ : Set ℝ), hA.prod isOpen_univ⟩) {ζ : 𝔼 → ℝ}
    (hζ : ContDiff ℝ 2 ζ) (hζA : tsupport ζ ⊆ A) :
    ((f.smulSpace ζ).indicator (tsupport ζ ×ˢ (univ : Set ℝ))).IsWeak ⊤ := by
  have he1 := hf.smulSpace hA (fun z hz => hz.1) hζ.contDiffOn
  set O₁ : Opens 𝕏 := ⟨A ×ˢ (univ : Set ℝ), hA.prod isOpen_univ⟩
  set O₂ : Opens 𝕏 := ⟨(tsupport ζ)ᶜ ×ˢ (univ : Set ℝ),
    (isClosed_tsupport ζ).isOpen_compl.prod isOpen_univ⟩
  have h1 : ((f.smulSpace ζ).indicator (tsupport ζ ×ˢ (univ : Set ℝ))).IsWeak O₁ := by
    have heq : ∀ (a : 𝕏 → ℂ), (∀ z : 𝕏, z.1 ∉ tsupport ζ → a z = 0) →
        ∀ z ∈ (O₁ : Set 𝕏), a z = (tsupport ζ ×ˢ (univ : Set ℝ)).indicator a z :=
      fun a ha z _ => by
        by_cases hK : z.1 ∈ tsupport ζ
        · rw [indicator_of_mem (show z ∈ tsupport ζ ×ˢ (univ : Set ℝ) from ⟨hK, trivial⟩)]
        · rw [indicator_of_notMem (fun hm : z ∈ tsupport ζ ×ˢ (univ : Set ℝ) => hK hm.1),
            ha z hK]
    have hz := fun (z : 𝕏) (hz : z.1 ∉ tsupport ζ) => smulSpace_eq_zero f hz
    exact he1.congr (heq _ fun z h => (hz z h).1) (heq _ fun z h => (hz z h).2.1)
      (fun i => heq _ fun z h => (hz z h).2.2.1 i)
      (fun i j => heq _ fun z h => (hz z h).2.2.2 i j)
  have h2 : ((f.smulSpace ζ).indicator (tsupport ζ ×ˢ (univ : Set ℝ))).IsWeak O₂ := by
    have hz : ∀ (a : 𝕏 → ℂ), ∀ z ∈ (O₂ : Set 𝕏),
        (tsupport ζ ×ˢ (univ : Set ℝ)).indicator a z = 0 := fun a z hz =>
      indicator_of_notMem (fun hm : z ∈ tsupport ζ ×ˢ (univ : Set ℝ) => hz.1 hm.1) a
    exact isWeak_of_eq_zero (hz _) (hz _) (fun i => hz _) (fun i j => hz _)
  have hO : (⊤ : Opens 𝕏) = O₁ ⊔ O₂ := by
    refine le_antisymm (fun z _ => ?_) le_top
    change z ∈ ((O₁ ⊔ O₂ : Opens 𝕏) : Set 𝕏)
    rw [Opens.coe_sup]
    by_cases hK : z.1 ∈ tsupport ζ
    · exact Or.inl ⟨hζA hK, trivial⟩
    · exact Or.inr ⟨hK, trivial⟩
  rw [hO]
  exact h1.sup h2

/-- The componentwise sum of a finite family of families. -/
def fsum {ι : Type*} [Fintype ι] (F : ι → W21Fam n) : W21Fam n :=
  ⟨fun z => ∑ i, (F i).u z, fun z => ∑ i, (F i).ut z, fun a z => ∑ i, (F i).ux a z,
    fun a b z => ∑ i, (F i).uxx a b z⟩

theorem IsWeak.fsum {ι : Type*} [Fintype ι] {F : ι → W21Fam n} {O : Opens 𝕏}
    (h : ∀ i, (F i).IsWeak O) : (W21Fam.fsum F).IsWeak O :=
  ⟨fun a => HasWeakLineDerivOn.sum _ fun i _ => (h i).1 a,
    fun a b => HasWeakLineDerivOn.sum _ fun i _ => (h i).2.1 a b,
    HasWeakLineDerivOn.sum _ fun i _ => (h i).2.2⟩

theorem fnorm_fsum_le {ι : Type*} [Fintype ι] {F : ι → W21Fam n} {q : ℝ≥0∞} (hq : 1 ≤ q)
    {μ : Measure 𝕏} : (W21Fam.fsum F).fnorm q μ ≤ ncomp n * ∑ i, (F i).fnorm q μ := by
  refine fnorm_le_of_forall ?_ ?_ (fun a => ?_) (fun a b => ?_) <;>
    refine (eLpNorm_fun_sum_le hq _).trans (Finset.sum_le_sum fun i _ => ?_)
  · exact eLpNorm_u_le_fnorm q μ (F i)
  · exact eLpNorm_ut_le_fnorm q μ (F i)
  · exact eLpNorm_ux_le_fnorm q μ (F i) a
  · exact eLpNorm_uxx_le_fnorm q μ (F i) a b

end W21Fam

/-- The charts of a `C²` domain as `BdryChart`s. -/
theorem exists_bdryChart_of_isC2Domain {hn : 0 < n} {Ω : Set 𝔼} (hΩ : EllipticPDE.IsC2Domain hn Ω)
    {x : 𝔼} (hx : x ∈ frontier Ω) : ∃ C : BdryChart Ω ⟨0, hn⟩, x ∈ C.U := by
  obtain ⟨U, V, Φ, Ψ, hU, hV, hxU, hΦ, hΨ, hl, hr, hΦc, hΨc, hmem⟩ :=
    ((EllipticPDE.isC2Domain_iff hn Ω).1 hΩ).2.2.2 x hx
  exact ⟨⟨U, V, Φ, Ψ, hU, hV, hΦ, hΨ, hl, hr, hΦc, hΨc, hmem⟩, hxU⟩

/-- The interior piece: a cut-off with compact support in `Ω`, extended by zero. -/
theorem exists_interiorExtension {Ω : Set 𝔼} (hΩ : IsOpen Ω) {p : ℝ} (hp : 1 ≤ p)
    {η : 𝔼 → ℝ} (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hηΩ : tsupport η ⊆ Ω) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : W21Fam n,
      f.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩ.prod isOpen_univ⟩ →
      f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      ∃ E : W21Fam n, IsW21pSobolev p univ E.u E.ut E.ux E.uxx ∧
        (∀ z : 𝕏, z.1 ∈ Ω → E.u z = η z.1 • f.u z) ∧
        E.fnorm (ENNReal.ofReal p) volume ≤
          K * f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) := by
  obtain ⟨M, g0, g1, g2⟩ := exists_bound_cutoff hη hηc
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp
  have hN := W21Fam.ncomp_ne_top n
  refine ⟨W21Fam.ncomp n * (4 * M), ENNReal.mul_ne_top hN (ENNReal.mul_ne_top (by norm_num)
    ENNReal.coe_ne_top), fun f hf hfq => ?_⟩
  have hsub : volume.restrict (tsupport η ×ˢ (univ : Set ℝ)) ≤
      volume.restrict (Ω ×ˢ (univ : Set ℝ)) :=
    Measure.restrict_mono (prod_mono hηΩ le_rfl) le_rfl
  have hm : MeasurableSet (tsupport η ×ˢ (univ : Set ℝ)) :=
    (isClosed_tsupport η).measurableSet.prod MeasurableSet.univ
  have hb : ((f.smulSpace η).indicator (tsupport η ×ˢ (univ : Set ℝ))).fnorm q volume ≤
      W21Fam.ncomp n * (4 * M) * f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ))) := by
    rw [W21Fam.fnorm_indicator hm]
    refine (W21Fam.fnorm_smulSpace_le hq1
      ((W21Fam.aemeas_of_fnorm_ne_top hfq.ne).mono hsub) hη g0 g1 g2).trans ?_
    calc _ ≤ W21Fam.ncomp n * (4 * (M * f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ))))) := by
          gcongr; exact W21Fam.fnorm_mono_measure f q hsub
      _ = _ := by ring
  have hE : ((f.smulSpace η).indicator (tsupport η ×ˢ (univ : Set ℝ))).fnorm q volume < ⊤ :=
    hb.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_ne_top hN (ENNReal.mul_ne_top (by norm_num)
      ENNReal.coe_ne_top)).lt_top hfq)
  obtain ⟨n1, n2, n3, n4⟩ := W21Fam.memLp_of_fnorm_lt_top hE
  refine ⟨_, ⟨by rw [Measure.restrict_univ]; exact n1, by rw [Measure.restrict_univ]; exact n3,
    by rw [Measure.restrict_univ]; exact n4, by rw [Measure.restrict_univ]; exact n2, ?_⟩,
    fun z _ => ?_, hb⟩
  · rw [opens_interior_univ]
    exact hf.smulSpace_indicator hΩ hη hηΩ
  · simp only [W21Fam.indicator]
    by_cases hz : z.1 ∈ tsupport η
    · rw [indicator_of_mem (show z ∈ tsupport η ×ˢ (univ : Set ℝ) from ⟨hz, trivial⟩)]
      rfl
    · rw [indicator_of_notMem (fun hm : z ∈ tsupport η ×ˢ (univ : Set ℝ) => hz hm.1),
        image_eq_zero_of_notMem_tsupport hz, zero_smul]

/-- **Extension in space for a bounded `C²` domain**, with a constant depending only on `Ω`,
`n` and `p`. -/
theorem exists_spaceExtension (hn : 0 < n) {Ω : Set 𝔼} (hΩ : EllipticPDE.IsC2Domain hn Ω)
    {p : ℝ} (hp : 1 ≤ p) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : W21Fam n,
      f.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩ.isOpen.prod isOpen_univ⟩ →
      f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      f.fnorm 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      ∃ E : W21Fam n, IsW21pSobolev p univ E.u E.ut E.ux E.uxx ∧
        (∀ z : 𝕏, z.1 ∈ Ω → E.u z = f.u z) ∧
        E.fnorm (ENNReal.ofReal p) volume ≤
          K * f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) := by
  classical
  have hΩo := hΩ.isOpen
  have hC : ∀ x : frontier Ω, ∃ C : BdryChart Ω ⟨0, hn⟩, (x : 𝔼) ∈ C.U := fun x =>
    exists_bdryChart_of_isC2Domain hΩ x.2
  choose C hC using hC
  set W : 𝔼 → Set 𝔼 := fun x =>
    if h : x ∈ frontier Ω then (C ⟨x, h⟩).U ∩ Metric.ball x 1 else ∅ with hWdef
  have hWo : ∀ x, IsOpen (W x) := fun x => by
    by_cases h : x ∈ frontier Ω
    · simp only [hWdef, h, ↓reduceDIte]; exact (C ⟨x, h⟩).isOpen_U.inter Metric.isOpen_ball
    · simp only [hWdef, h, ↓reduceDIte]; exact isOpen_empty
  have hWb : ∀ x, Bornology.IsBounded (W x) := fun x => by
    by_cases h : x ∈ frontier Ω
    · simp only [hWdef, h, ↓reduceDIte]; exact Metric.isBounded_ball.subset inter_subset_right
    · simp only [hWdef, h, ↓reduceDIte]; exact Bornology.isBounded_empty
  have hWU : ∀ x (h : x ∈ frontier Ω), W x ⊆ (C ⟨x, h⟩).U := fun x h => by
    simp only [hWdef, h, ↓reduceDIte]; exact inter_subset_left
  obtain ⟨s, hs⟩ := hΩ.isCompact_frontier.elim_finite_subcover (fun x : frontier Ω => W x)
    (fun x => hWo x) fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, by
      simp only [hWdef, hx, ↓reduceDIte]; exact ⟨hC ⟨x, hx⟩, Metric.mem_ball_self one_pos⟩⟩
  set s' := s.image Subtype.val
  have hcov : frontier Ω ⊆ ⋃ x ∈ s', W x := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs hx)
    exact mem_iUnion₂.2 ⟨y, Finset.mem_image_of_mem _ hy, hxy⟩
  obtain ⟨η, hη2, hηc, -, hη0, hηW, hη1⟩ := ParabolicOblique.Flatten.exists_flat_partition hΩo
    hΩ.isBounded (fun x _ => hWo x) (fun x _ => hWb x) hcov
  have hfr : ∀ x : s', (x : 𝔼) ∈ frontier Ω := fun x => by
    obtain ⟨y, -, hy⟩ := Finset.mem_image.1 x.2
    exact hy ▸ y.2
  have hpiece : ∀ o : Option s', ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ f : W21Fam n,
      f.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩo.prod isOpen_univ⟩ →
      f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      f.fnorm 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ →
      ∃ E : W21Fam n, IsW21pSobolev p univ E.u E.ut E.ux E.uxx ∧
        (∀ z : 𝕏, z.1 ∈ Ω → E.u z = η o z.1 • f.u z) ∧
        E.fnorm (ENNReal.ofReal p) volume ≤
          K * f.fnorm (ENNReal.ofReal p) (volume.restrict (Ω ×ˢ (univ : Set ℝ))) := by
    intro o
    rcases o with _ | x
    · obtain ⟨K, hK, h⟩ := exists_interiorExtension hΩo hp (hη2 none) (hηc none) hη0
      exact ⟨K, hK, fun f hf hfq _ => h f hf hfq⟩
    · exact (C ⟨x, hfr x⟩).exists_chartExtension hΩo hp (hη2 (some x)) (hηc (some x))
        ((hηW x).trans (hWU x (hfr x)))
  choose K hK hE using hpiece
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp
  have hN := W21Fam.ncomp_ne_top n
  have hKs : ∑ o, K o ≠ ⊤ := ENNReal.sum_ne_top.2 fun o _ => hK o
  refine ⟨W21Fam.ncomp n * ∑ o, K o, ENNReal.mul_ne_top hN hKs, fun f hf hfq hf1 => ?_⟩
  choose E hE1 hE2 hE3 using fun o => hE o f hf hfq hf1
  set F := f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ)))
  have hb : (W21Fam.fsum E).fnorm q volume ≤ W21Fam.ncomp n * ∑ o, K o * F :=
    (W21Fam.fnorm_fsum_le hq1).trans (by gcongr with o; exact hE3 o)
  have hb' : (W21Fam.fsum E).fnorm q volume ≤ W21Fam.ncomp n * (∑ o, K o) * F := by
    rw [mul_assoc, Finset.sum_mul]; exact hb
  have hfin : (W21Fam.fsum E).fnorm q volume < ⊤ :=
    hb'.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_ne_top hN hKs).lt_top hfq)
  obtain ⟨n1, n2, n3, n4⟩ := W21Fam.memLp_of_fnorm_lt_top hfin
  refine ⟨W21Fam.fsum E, ⟨by rw [Measure.restrict_univ]; exact n1,
    by rw [Measure.restrict_univ]; exact n3, by rw [Measure.restrict_univ]; exact n4,
    by rw [Measure.restrict_univ]; exact n2, ?_⟩, fun z hz => ?_, hb'⟩
  · exact (W21Fam.IsWeak.fsum fun o => (hE1 o).isW21Weak)
  · change ∑ o, (E o).u z = f.u z
    rw [Finset.sum_congr rfl fun o _ => hE2 o z hz, ← Finset.sum_smul,
      hη1 z.1 (subset_closure hz), one_smul]

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
