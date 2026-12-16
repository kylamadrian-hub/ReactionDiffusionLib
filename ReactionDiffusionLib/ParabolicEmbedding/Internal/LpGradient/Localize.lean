/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.EmbeddingOnePlus

/-!
# Reduction of the `L^q` embeddings on a bounded cylinder to the whole space (internal)

For a bounded `C²` domain `Ω ⊆ ℝⁿ`, `1 ≤ p` and `T₀ > 0`, every `u ∈ W^{2,1}_p(Ω × (0, T])`,
`T ≥ T₀`, extends to `E ∈ W^{2,1}_p(ℝⁿ⁺¹)` with `E = u` and `D_i E = D_i u` almost everywhere on
the cylinder and `‖E‖_{W^{2,1}_p(ℝⁿ⁺¹)} ≤ K ‖u‖_{W^{2,1}_p(Q_T)}`, one `K` for all `T ≥ T₀`
(`exists_wholeSpace_extension`). Consequently an `L^q` bound for `D_i u` (or for `u`) on the
whole space gives the same bound on every cylinder `Ω × (0, T]`, `T ≥ T₀`, with one constant
(`gradient_bound_of_wholeSpace`, `lp_bound_of_wholeSpace`).

The extension is the one used for the bounded-cylinder embedding: reflection in time with a
cut-off (`IsW21pSobolev.exists_timeExtension`), then extension in space through `C²` charts
(`exists_spaceExtension`). The spatial derivatives are identified on the open cylinder by
uniqueness of weak derivatives.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.15).
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, p. 29.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TopologicalSpace TauCeti
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The `L^q` bound for the spatial gradient on the whole space `ℝⁿ⁺¹`. -/
def WholeSpaceGradBound (n : ℕ) (p q : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
    IsW21pSobolev p univ u ut ux uxx →
      ∀ i, eLpNorm (ux i) (ENNReal.ofReal q) volume ≤ C * w21Norm volume p u ut ux uxx

/-- The `L^q` bound for the function on the whole space `ℝⁿ⁺¹`. -/
def WholeSpaceLpBound (n : ℕ) (p q : ℝ) : Prop :=
  ∃ C : ℝ≥0, ∀ (u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ)
    (uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℂ),
    IsW21pSobolev p univ u ut ux uxx →
      eLpNorm u (ENNReal.ofReal q) volume ≤ C * w21Norm volume p u ut ux uxx

/-- The top `Ω × {T}` of the cylinder is a null set. -/
theorem volume_prod_Ioc_diff_Ioo (Ω : Set 𝔼) (T : ℝ) :
    volume ((Ω ×ˢ Ioc (0 : ℝ) T) \ (Ω ×ˢ Ioo 0 T)) = 0 := by
  refine measure_mono_null (t := (univ : Set 𝔼) ×ˢ ({T} : Set ℝ)) ?_ ?_
  · rintro ⟨x, t⟩ ⟨⟨_, ht0, htT⟩, hno⟩
    refine ⟨mem_univ x, ?_⟩
    by_contra hne
    exact hno ⟨‹x ∈ Ω›, ht0, lt_of_le_of_ne htT hne⟩
  · rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

/-- Two functions with the same values a.e. on `Q` have the same weak spatial derivatives a.e. on
`Q`, if `Q` differs from an open subset `O` by a null set. -/
theorem ux_ae_eq_of_ae_eq {p : ℝ} {Q O : Set 𝕏} (hO : IsOpen O) (hOQ : O ⊆ Q)
    (hnull : volume (Q \ O) = 0) {u ut v vt : 𝕏 → ℂ} {ux vx : Fin n → 𝕏 → ℂ}
    {uxx vxx : Fin n → Fin n → 𝕏 → ℂ} (hv : IsW21pSobolev p univ v vt vx vxx)
    (hu : IsW21pSobolev p Q u ut ux uxx) (heq : v =ᵐ[volume.restrict Q] u) (i : Fin n) :
    vx i =ᵐ[volume.restrict Q] ux i := by
  let O' : Opens 𝕏 := ⟨O, hO⟩
  have h1 : HasWeakLineDerivOn volume O' v (vx i) (EuclideanSpace.single i 1, 0) :=
    (hv.2.2.2.2.1 i).mono (fun x _ => by
      change x ∈ interior (univ : Set 𝕏); rw [interior_univ]; trivial)
  have h2 : HasWeakLineDerivOn volume O' u (ux i) (EuclideanSpace.single i 1, 0) :=
    (hu.2.2.2.2.1 i).mono (interior_maximal hOQ hO)
  have h3 := (h1.congr_ae (ae_restrict_of_ae_restrict_of_subset hOQ heq)).ae_eq h2
  have hQO : volume.restrict Q = volume.restrict O := by
    refine Measure.restrict_congr_set (ae_eq_set.2 ⟨hnull, ?_⟩)
    rw [sdiff_eq_empty.2 hOQ, measure_empty]
  rw [hQO]
  exact h3

/-- **Extension of `W^{2,1}_p(Ω × (0, T])` to the whole space, one constant for all
`T ≥ T₀`.** -/
theorem exists_wholeSpace_extension (hn : 0 < n) {Ω : Set 𝔼}
    (hΩ : EllipticPDE.IsC2Domain hn Ω) {p : ℝ} (hp1 : 1 ≤ p) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ ∀ T : ℝ, T₀ ≤ T → ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ)
      (uxx : Fin n → Fin n → 𝕏 → ℂ), IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
      ∃ E : W21Fam n, IsW21pSobolev p univ E.u E.ut E.ux E.uxx ∧
        E.u =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∧
        (∀ i, E.ux i =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] ux i) ∧
        w21Norm volume p E.u E.ut E.ux E.uxx ≤
          K * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  have hp0 : 0 < p := by linarith
  have hΩf : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  obtain ⟨Kt, hKt, htime⟩ := IsW21pSobolev.exists_timeExtension hp1 hΩ.isOpen hΩf hT₀
  obtain ⟨Kx, hKx, hspace⟩ := exists_spaceExtension hn hΩ hp1
  set N := W21Fam.ncomp n
  have hN : N ≠ ⊤ := W21Fam.ncomp_ne_top n
  have hNp : N ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hN
  set Ctot : ℝ≥0∞ := N ^ (1 / p) * (Kx * (N * Kt))
  have hCtot : Ctot ≠ ⊤ := ENNReal.mul_ne_top hNp
    (ENNReal.mul_ne_top hKx (ENNReal.mul_ne_top hN hKt))
  refine ⟨Ctot, hCtot, fun T hT u ut ux uxx h => ?_⟩
  set q : ℝ≥0∞ := ENNReal.ofReal p
  have hq1 : 1 ≤ q := ENNReal.one_le_ofReal.2 hp1
  obtain ⟨v, vt, vx, vxx, hv, hvu, hvz, hb0, hbt, hbx, hbxx⟩ := htime T hT u ut ux uxx h
  set W := w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx
  have hW : W < ⊤ := by
    have r : ∀ {g : 𝕏 → ℂ}, MemLp g q (volume.restrict (Ω ×ˢ Ioc 0 T)) →
        eLpNorm g q (volume.restrict (Ω ×ˢ Ioc 0 T)) ^ p ≠ ⊤ := fun hg =>
      ENNReal.rpow_ne_top_of_nonneg hp0.le hg.ne
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
    exact ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨r h.1,
      ENNReal.sum_ne_top.2 fun i _ => r (h.2.1 i)⟩, ENNReal.sum_ne_top.2 fun i _ =>
        ENNReal.sum_ne_top.2 fun j _ => r (h.2.2.1 i j)⟩, r h.2.2.2.1⟩
  set f : W21Fam n := ⟨v, vt, vx, vxx⟩
  have hfq : f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ))) ≤ N * (Kt * W) :=
    W21Fam.fnorm_le_of_forall hb0 hbt hbx hbxx
  have hfq' : f.fnorm q (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ :=
    hfq.trans_lt (ENNReal.mul_lt_top hN.lt_top (ENNReal.mul_lt_top hKt.lt_top hW))
  have hm : MeasurableSet (Ω ×ˢ (univ : Set ℝ)) :=
    hΩ.isOpen.measurableSet.prod MeasurableSet.univ
  have hL1 : ∀ {c : 𝕏 → ℂ}, MemLp c q (volume.restrict (Ω ×ˢ (univ : Set ℝ))) →
      (∀ y : 𝕏, y.2 ∉ Ioo (-T) (3 * T) → c y = 0) →
      eLpNorm c 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ := fun {c} hc hc0 => by
    rw [← eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet]
    have hi : MemLp ((Ω ×ˢ (univ : Set ℝ)).indicator c) q volume :=
      (memLp_indicator_iff_restrict hm.nullMeasurableSet).2 hc
    exact hi.mono_exponent_of_measure_support_ne_top (s := Ω ×ˢ Ioo (-T) (3 * T))
      (fun y hy => by
        by_cases hyΩ : y ∈ Ω ×ˢ (univ : Set ℝ)
        · rw [indicator_of_mem hyΩ]
          exact hc0 y fun ht => hy ⟨hyΩ.1, ht⟩
        · exact indicator_of_notMem hyΩ c)
      (volume_prod_Ioo_lt_top hΩf _ _).ne hq1
  obtain ⟨c1, c2, c3, c4⟩ := W21Fam.memLp_of_fnorm_lt_top hfq'
  have hf1 : f.fnorm 1 (volume.restrict (Ω ×ˢ (univ : Set ℝ))) < ⊤ := by
    simp only [W21Fam.fnorm]
    refine ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
      ⟨hL1 c1 fun y hy => (hvz y hy).1, hL1 c2 fun y hy => (hvz y hy).2.1⟩,
      ENNReal.sum_lt_top.2 fun i _ => hL1 (c3 i) fun y hy => (hvz y hy).2.2.1 i⟩,
      ENNReal.sum_lt_top.2 fun i _ => ENNReal.sum_lt_top.2 fun j _ =>
        hL1 (c4 i j) fun y hy => (hvz y hy).2.2.2 i j⟩
  have hfw : f.IsWeak ⟨Ω ×ˢ (univ : Set ℝ), hΩ.isOpen.prod isOpen_univ⟩ := by
    have hw := hv.isW21Weak
    rwa [show (⟨interior (Ω ×ˢ (univ : Set ℝ)), isOpen_interior⟩ : Opens 𝕏) =
      ⟨Ω ×ˢ (univ : Set ℝ), hΩ.isOpen.prod isOpen_univ⟩ from
        Opens.ext (hΩ.isOpen.prod isOpen_univ).interior_eq] at hw
  obtain ⟨E, hE, hEf, hEb⟩ := hspace f hfw hfq' hf1
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) T) :=
    hΩ.isOpen.measurableSet.prod measurableSet_Ioc
  have hEu : E.u =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u :=
    Filter.EventuallyEq.trans ((ae_restrict_iff' hQm).2
      (Eventually.of_forall fun z hz => hEf z hz.1)) hvu
  refine ⟨E, hE, hEu, fun i => ux_ae_eq_of_ae_eq (hΩ.isOpen.prod isOpen_Ioo)
    (prod_mono le_rfl Ioo_subset_Ioc_self) (volume_prod_Ioc_diff_Ioo Ω T) hE h hEu i, ?_⟩
  calc w21Norm volume p E.u E.ut E.ux E.uxx
      ≤ N ^ (1 / p) * E.fnorm q volume := w21Norm_le_fnorm hp1 volume E
    _ ≤ N ^ (1 / p) * (Kx * (N * (Kt * W))) := by
        gcongr; exact hEb.trans (by gcongr)
    _ = Ctot * W := by simp only [Ctot]; ring

/-- **Reduction of the gradient bound to the whole space.** A whole-space bound
`‖D_i E‖_{L^q(ℝⁿ⁺¹)} ≤ C ‖E‖_{W^{2,1}_p(ℝⁿ⁺¹)}` gives, with one constant for all `T ≥ T₀`,
`(Σ_i ‖D_i u‖_{L^q(Q_T)}^q)^{1/q} ≤ C' ‖u‖_{W^{2,1}_p(Q_T)}`, `Q_T = Ω × (0, T]`. -/
theorem gradient_bound_of_wholeSpace (hn : 0 < n) {Ω : Set 𝔼}
    (hΩ : EllipticPDE.IsC2Domain hn Ω) {p q : ℝ} (hp : 1 ≤ p) (hq : 0 < q)
    (hW : WholeSpaceGradBound n p q) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        (∑ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ^ q) ^
            (1 / q) ≤
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  obtain ⟨CW, hCW⟩ := hW
  obtain ⟨K, hK, hext⟩ := exists_wholeSpace_extension hn hΩ hp hT₀
  have hn' : ((n : ℝ≥0∞) ^ (1 / q)) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (ENNReal.natCast_ne_top n)
  set Ctot : ℝ≥0∞ := (n : ℝ≥0∞) ^ (1 / q) * (CW * K)
  have hCtot : Ctot ≠ ⊤ := ENNReal.mul_ne_top hn' (ENNReal.mul_ne_top ENNReal.coe_ne_top hK)
  refine ⟨Ctot.toNNReal, fun T hT u ut ux uxx h => ?_⟩
  rw [ENNReal.coe_toNNReal hCtot]
  obtain ⟨E, hE, -, hEx, hEb⟩ := hext T hT u ut ux uxx h
  set W := w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx
  set A : ℝ≥0∞ := CW * (K * W)
  have hi : ∀ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤ A :=
    fun i => calc
      eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T))
          = eLpNorm (E.ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
        eLpNorm_congr_ae (hEx i).symm
      _ ≤ eLpNorm (E.ux i) (ENNReal.ofReal q) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
      _ ≤ CW * w21Norm volume p E.u E.ut E.ux E.uxx := hCW _ _ _ _ hE i
      _ ≤ A := by simp only [A]; exact mul_le_mul_right hEb _
  calc (∑ i, eLpNorm (ux i) (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ^ q) ^
        (1 / q)
      ≤ (∑ _i : Fin n, A ^ q) ^ (1 / q) := by
        gcongr with i
        exact hi i
    _ = (n : ℝ≥0∞) ^ (1 / q) * A := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hq.ne']
    _ = Ctot * W := by simp only [Ctot, A]; ring

/-- **Reduction of the `L^q` bound to the whole space.** A whole-space bound
`‖E‖_{L^q(ℝⁿ⁺¹)} ≤ C ‖E‖_{W^{2,1}_p(ℝⁿ⁺¹)}` gives, with one constant for all `T ≥ T₀`,
`‖u‖_{L^q(Q_T)} ≤ C' ‖u‖_{W^{2,1}_p(Q_T)}`, `Q_T = Ω × (0, T]`. -/
theorem lp_bound_of_wholeSpace (hn : 0 < n) {Ω : Set 𝔼}
    (hΩ : EllipticPDE.IsC2Domain hn Ω) {p q : ℝ} (hp : 1 ≤ p)
    (hW : WholeSpaceLpBound n p q) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        eLpNorm u (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) ≤
          C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
  obtain ⟨CW, hCW⟩ := hW
  obtain ⟨K, hK, hext⟩ := exists_wholeSpace_extension hn hΩ hp hT₀
  set Ctot : ℝ≥0∞ := CW * K
  have hCtot : Ctot ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hK
  refine ⟨Ctot.toNNReal, fun T hT u ut ux uxx h => ?_⟩
  rw [ENNReal.coe_toNNReal hCtot]
  obtain ⟨E, hE, hEu, -, hEb⟩ := hext T hT u ut ux uxx h
  calc eLpNorm u (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T))
      = eLpNorm E.u (ENNReal.ofReal q) (volume.restrict (Ω ×ˢ Ioc 0 T)) :=
        eLpNorm_congr_ae hEu.symm
    _ ≤ eLpNorm E.u (ENNReal.ofReal q) volume :=
        eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ CW * w21Norm volume p E.u E.ut E.ux E.uxx := hCW _ _ _ _ hE
    _ ≤ CW * (K * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) := by gcongr
    _ = Ctot * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx := by
        simp only [Ctot]; ring

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
