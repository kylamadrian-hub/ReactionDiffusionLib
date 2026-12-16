/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.EmbeddingOnePlus
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNorm
import ReactionDiffusionLib.ParabolicEmbedding.Internal.WholeSpaceHolder

/-!
# The parabolic Sobolev embedding on a bounded cylinder, case `0 < m < 1` (internal)

For a bounded `C²` domain `Ω ⊆ ℝⁿ`, `(n+2)/2 < p < n+2` (that is, `0 < m = 2 − (n+2)/p < 1`)
and `T₀ > 0`, there is one constant `C` such that for every `T ≥ T₀` and every
`u ∈ W^{2,1}_p(Ω × (0, T])` (Chen's weak class) a representative `U` of `u` is continuous on the
closed cylinder and `|U|_{m; Q_T} = |U|_0 + [U]_m ≤ C ‖u‖_{W^{2,1}_p(Q_T)}`
(`parabolic_sobolev_embedding_holder`). This is the half `0 < m < 1` of the bounded-cylinder
embedding in the formulation of Chen's book; the clause for `1 < m < 2` is vacuous here.

Proof: as for `parabolic_sobolev_embedding_onePlus`: extension in time
(`IsW21pSobolev.exists_timeExtension`), then in space (`exists_spaceExtension`), then the
whole-space embedding of order `m` (`IsW21pSobolev.exists_holderNorm_univ_of_lt`, obtained from
`exists_holderNorm_le_w21Norm_of_lt` in Chen's coordinates), and restriction of the suprema
from `ℝⁿ⁺¹` to the cylinder.

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 3.4, p. 38.
* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80, inequality (3.16).
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem holderNorm_comp_toSupCoord_le {F : Type*} [NormedAddCommGroup F] {α : ℝ} (hα : 0 ≤ α)
    (f : (Fin n → ℝ) × ℝ → F) :
    holderNorm α univ (f ∘ toSupCoord) ≤ holderNorm α univ f :=
  add_le_add (supNormOn_comp_toSupCoord_le f) (holderSeminormOn_comp_toSupCoord_le hα f)

theorem holderNorm_mono {Q Q' : Set 𝕏} (h : Q ⊆ Q') (α : ℝ) (f : 𝕏 → ℂ) :
    holderNorm α Q f ≤ holderNorm α Q' f :=
  add_le_add (supNormOn_mono h f) (holderSeminormOn_mono h α f)

/-- **Parabolic Sobolev embedding of order `m ∈ (0, 1)` on the whole space, weak derivatives,
Chen's coordinates.** For `(n+2)/2 < p < n+2` and `m = 2 − (n+2)/p`, every
`u ∈ W^{2,1}_p(ℝ^{n+1})` (Chen, Definition 1.1) has a continuous representative `U` with
`|U|_{m;ℝ^{n+1}} ≤ C(n, p) ‖u‖_{W^{2,1}_p(ℝ^{n+1})}` (Euclidean parabolic distance). -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.exists_holderNorm_univ_of_lt
    {p : ℝ} (hpl : ((n : ℝ) + 2) / 2 < p)
    (hpu : p < (n : ℝ) + 2) :
    ∃ C : ℝ≥0, ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
      IsW21pSobolev p univ u ut ux uxx →
      ∃ U : 𝕏 → ℂ, Continuous U ∧ U =ᵐ[volume] u ∧
        holderNorm (2 - (n + 2 : ℝ) / p) univ U ≤ C * w21Norm volume p u ut ux uxx := by
  obtain ⟨C, hC⟩ := exists_holderNorm_le_w21Norm_of_lt (d := n) hpl hpu
  refine ⟨C, fun u ut ux uxx h => ?_⟩
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hpl
  have hp1 : 1 ≤ p := by linarith
  obtain ⟨U', hU'c, hU'ae, hnorm⟩ := hC _ _ _ _ (h.isW12pSobolev_univ hp1)
  refine ⟨U' ∘ toSupCoord, hU'c.comp continuous_toSupCoord, ?_, ?_⟩
  · filter_upwards [measurePreserving_toTimeFirst.quasiMeasurePreserving.ae hU'ae] with X hX
    rw [Function.comp_apply, toSpaceFirst_toTimeFirst] at hX
    exact hX
  · have hm : 0 ≤ 2 - (n + 2 : ℝ) / p := by
      rw [sub_nonneg, div_le_iff₀ hp0]; linarith
    calc holderNorm (2 - (n + 2 : ℝ) / p) univ (U' ∘ toSupCoord)
        ≤ holderNorm (2 - (n + 2 : ℝ) / p) univ U' := holderNorm_comp_toSupCoord_le hm U'
      _ ≤ _ := hnorm
      _ = C * w21Norm volume p u ut ux uxx := by rw [w21Norm_comp_toSpaceFirst h]

/-- **Parabolic Sobolev embedding on a bounded `C²` cylinder, case `0 < m < 1`**
(`(n+2)/2 < p < n+2`): the statement of Chen, Ch. 2, Theorem 3.4, with one constant for all
`T ≥ T₀`. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_holder
    (hn : 0 < n) {Ω : Set 𝔼}
    (hΩ : EllipticPDE.IsC2Domain hn Ω) {p : ℝ} (hpl : ((n : ℝ) + 2) / 2 < p)
    (hpu : p < (n : ℝ) + 2) {T₀ : ℝ} (hT₀ : 0 < T₀) :
    ∃ C : ℝ≥0, ∀ T : ℝ, T₀ ≤ T →
      ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
        IsW21pSobolev p (Ω ×ˢ Ioc 0 T) u ut ux uxx →
        ∃ U : 𝕏 → ℂ,
          ContinuousOn U (closure (Ω ×ˢ Ioc 0 T)) ∧
          U =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] u ∧
          (2 - (n + 2 : ℝ) / p < 1 →
            holderNorm (2 - (n + 2 : ℝ) / p) (Ω ×ˢ Ioc 0 T) U ≤
              C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) ∧
          (1 < 2 - (n + 2 : ℝ) / p →
            ∃ G : Fin n → 𝕏 → ℂ,
              (∀ i, ∀ X ∈ Ω ×ˢ Ioc 0 T,
                HasDerivAt (fun s : ℝ => U (X.1 + s • EuclideanSpace.single i 1, X.2))
                  (G i X) 0) ∧
              holderNormOnePlus (1 - (n + 2 : ℝ) / p) Ω (Ioc 0 T) (Icc 0 T) U G ≤
                C * w21Norm (volume.restrict (Ω ×ˢ Ioc 0 T)) p u ut ux uxx) := by
  have hp0 : 0 < p := lt_of_le_of_lt (by positivity) hpl
  have hp1 : 1 ≤ p := by linarith
  have hm1 : 2 - (n + 2 : ℝ) / p < 1 := by
    have : 1 < (n + 2 : ℝ) / p := (one_lt_div hp0).2 hpu
    linarith
  have hΩf : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  obtain ⟨Kt, hKt, htime⟩ := IsW21pSobolev.exists_timeExtension hp1 hΩ.isOpen hΩf hT₀
  obtain ⟨Kx, hKx, hspace⟩ := exists_spaceExtension hn hΩ hp1
  obtain ⟨CW, hCW⟩ := IsW21pSobolev.exists_holderNorm_univ_of_lt hpl hpu
  set N := W21Fam.ncomp n
  have hN : N ≠ ⊤ := W21Fam.ncomp_ne_top n
  have hNp : N ^ (1 / p) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by positivity) hN
  set Ctot : ℝ≥0∞ := CW * (N ^ (1 / p) * (Kx * (N * Kt)))
  have hCtot : Ctot ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hNp
    (ENNReal.mul_ne_top hKx (ENNReal.mul_ne_top hN hKt)))
  refine ⟨Ctot.toNNReal, fun T hT u ut ux uxx h => ?_⟩
  rw [ENNReal.coe_toNNReal hCtot]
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
  -- `L¹` finiteness from the bounded time support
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
  obtain ⟨U, hUc, hUae, hhol⟩ := hCW _ _ _ _ hE
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) T) :=
    hΩ.isOpen.measurableSet.prod measurableSet_Ioc
  refine ⟨U, hUc.continuousOn, ?_, fun _ => ?_, fun h1 => absurd h1 (not_lt.2 hm1.le)⟩
  · refine Filter.EventuallyEq.trans (ae_restrict_of_ae hUae) (Filter.EventuallyEq.trans ?_ hvu)
    exact (ae_restrict_iff' hQm).2 (Eventually.of_forall fun z hz => hEf z hz.1)
  · calc holderNorm (2 - (n + 2 : ℝ) / p) (Ω ×ˢ Ioc 0 T) U
        ≤ holderNorm (2 - (n + 2 : ℝ) / p) univ U := holderNorm_mono (subset_univ _) _ U
      _ ≤ CW * w21Norm volume p E.u E.ut E.ux E.uxx := hhol
      _ ≤ CW * (N ^ (1 / p) * E.fnorm q volume) := by
          gcongr; exact w21Norm_le_fnorm hp1 volume E
      _ ≤ CW * (N ^ (1 / p) * (Kx * (N * (Kt * W)))) := by
          gcongr; exact hEb.trans (by gcongr)
      _ = Ctot * W := by simp only [Ctot]; ring

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
