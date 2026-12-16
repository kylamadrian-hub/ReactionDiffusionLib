/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.SpaceExtension
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.TimeExtension
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WholeSpaceWeak
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNorm
public import ReactionDiffusionLib.ParabolicEmbedding.Defs.HolderNormOnePlus
import ReactionDiffusionLib.ParabolicEmbedding.Internal.W21NormBound

/-!
# The parabolic Sobolev embedding on a bounded cylinder, case `1 < m < 2` (internal)

For a bounded `C²` domain `Ω ⊆ ℝⁿ`, `p > n + 2` (that is, `1 < m = 2 − (n+2)/p < 2`) and
`T₀ > 0`, there is one constant `C` such that for every `T ≥ T₀` and every
`u ∈ W^{2,1}_p(Ω × (0, T])` (Chen's weak class) a representative `U` of `u` is continuous on the
closed cylinder, has spatial derivatives `G i = D_i U` at every point of `Q_T`, and
`|U|_{m; Q_T} ≤ C ‖u‖_{W^{2,1}_p(Q_T)}` for the `k = 1`, `α = m − 1` norm
(`parabolic_sobolev_embedding_onePlus`). This is the half `1 < m < 2` of the bounded-cylinder
embedding in the formulation of Chen's book; the clause for `0 < m < 1` is vacuous here.

Proof: extension in time (`IsW21pSobolev.exists_timeExtension`, constant depending on `T₀`), then
in space (`exists_spaceExtension`, constant depending on `Ω, n, p`), then the whole-space
embedding (`IsW21pSobolev.exists_holderNormOnePlus_univ`), and restriction of the suprema from
`ℝⁿ⁺¹` to the cylinder.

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
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The `W^{2,1}_p` norm is bounded by the sum of the `L^p` norms of all components. -/
theorem w21Norm_le_fnorm {p : ℝ} (hp : 1 ≤ p) (μ : Measure 𝕏) (f : W21Fam n) :
    w21Norm μ p f.u f.ut f.ux f.uxx ≤
      W21Fam.ncomp n ^ (1 / p) * f.fnorm (ENNReal.ofReal p) μ := by
  have hp0 : 0 < p := by linarith
  set F := f.fnorm (ENNReal.ofReal p) μ
  have hpw : ∀ {a : ℝ≥0∞}, a ≤ F → a ^ p ≤ F ^ p := fun h => ENNReal.rpow_le_rpow h hp0.le
  have hS : eLpNorm f.u (ENNReal.ofReal p) μ ^ p + ∑ i, eLpNorm (f.ux i) (ENNReal.ofReal p) μ ^ p +
      ∑ i, ∑ j ∈ Finset.univ.filter (fun j => i ≤ j),
        eLpNorm (f.uxx i j) (ENNReal.ofReal p) μ ^ p +
      eLpNorm f.ut (ENNReal.ofReal p) μ ^ p ≤ W21Fam.ncomp n * F ^ p := by
    calc _ ≤ F ^ p + ∑ _i : Fin n, F ^ p + ∑ _i : Fin n, ∑ _j : Fin n, F ^ p + F ^ p := by
          refine add_le_add (add_le_add (add_le_add (hpw (W21Fam.eLpNorm_u_le_fnorm _ _ f))
            (Finset.sum_le_sum fun i _ => hpw (W21Fam.eLpNorm_ux_le_fnorm _ _ f i)))
            (Finset.sum_le_sum fun i _ => ?_)) (hpw (W21Fam.eLpNorm_ut_le_fnorm _ _ f))
          exact (Finset.sum_le_sum fun j _ => hpw (W21Fam.eLpNorm_uxx_le_fnorm _ _ f i j)).trans
            (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
      _ = W21Fam.ncomp n * F ^ p := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            W21Fam.ncomp]
          ring
  calc w21Norm μ p f.u f.ut f.ux f.uxx ≤ (W21Fam.ncomp n * F ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hS (by positivity)
    _ = W21Fam.ncomp n ^ (1 / p) * F := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), one_div,
          ENNReal.rpow_rpow_inv hp0.ne']

theorem supNormOn_mono {Q Q' : Set 𝕏} (h : Q ⊆ Q') (f : 𝕏 → ℂ) :
    supNormOn Q f ≤ supNormOn Q' f :=
  biSup_mono fun _ hX => h hX

theorem holderSeminormOn_mono {Q Q' : Set 𝕏} (h : Q ⊆ Q') (α : ℝ) (f : 𝕏 → ℂ) :
    holderSeminormOn α Q f ≤ holderSeminormOn α Q' f :=
  iSup₂_mono' fun X hX => ⟨X, h hX, iSup₂_mono' fun Y hY => ⟨Y, h hY, le_rfl⟩⟩

theorem timeHolderSeminormOn_mono {Ω Ω' : Set 𝔼} {I I' : Set ℝ} (hΩ : Ω ⊆ Ω') (hI : I ⊆ I')
    (β : ℝ) (f : 𝕏 → ℂ) : timeHolderSeminormOn β Ω I f ≤ timeHolderSeminormOn β Ω' I' f :=
  iSup₂_mono' fun x hx => ⟨x, hΩ hx, iSup₂_mono' fun t ht => ⟨t, hI ht,
    iSup₂_mono' fun τ hτ => ⟨τ, hI hτ, le_rfl⟩⟩⟩

theorem holderNormOnePlus_le_univ {Ω : Set 𝔼} {J I : Set ℝ} (α : ℝ) (U : 𝕏 → ℂ)
    (G : Fin n → 𝕏 → ℂ) :
    holderNormOnePlus α Ω J I U G ≤ holderNormOnePlus α univ univ univ U G := by
  unfold holderNormOnePlus
  have hQ : Ω ×ˢ J ⊆ (univ : Set 𝔼) ×ˢ (univ : Set ℝ) := fun _ _ => ⟨trivial, trivial⟩
  gcongr with i _ i _
  · exact supNormOn_mono hQ U
  · exact supNormOn_mono hQ (G i)
  · exact holderSeminormOn_mono hQ _ (G i)
  · exact timeHolderSeminormOn_mono (subset_univ _) (subset_univ _) _ U

/-- **Parabolic Sobolev embedding on a bounded `C²` cylinder, case `1 < m < 2`** (`p > n + 2`):
the statement of Chen, Ch. 2, Theorem 3.4, with one constant for all `T ≥ T₀`. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.parabolic_sobolev_embedding_onePlus
    (hn : 0 < n) {Ω : Set 𝔼}
    (hΩ : EllipticPDE.IsC2Domain hn Ω) {p : ℝ} (hp : (n : ℝ) + 2 < p) {T₀ : ℝ} (hT₀ : 0 < T₀) :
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
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hp1 : 1 ≤ p := by linarith
  have hp0 : 0 < p := by linarith
  have hm1 : 1 < 2 - (n + 2 : ℝ) / p := by
    have : (n + 2 : ℝ) / p < 1 := (div_lt_one hp0).2 hp
    linarith
  have hΩf : volume Ω < ⊤ := hΩ.isBounded.measure_lt_top
  obtain ⟨Kt, hKt, htime⟩ := IsW21pSobolev.exists_timeExtension hp1 hΩ.isOpen hΩf hT₀
  obtain ⟨Kx, hKx, hspace⟩ := exists_spaceExtension hn hΩ hp1
  obtain ⟨CW, hCW⟩ := IsW21pSobolev.exists_holderNormOnePlus_univ hp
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
  obtain ⟨U, G, hUc, hUae, hG, hhol⟩ := hCW _ _ _ _ hE
  have hQm : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) T) :=
    hΩ.isOpen.measurableSet.prod measurableSet_Ioc
  refine ⟨U, hUc.continuousOn, ?_, fun h1 => absurd h1 (not_lt.2 hm1.le),
    fun _ => ⟨G, fun i X _ => hG i X, ?_⟩⟩
  · refine Filter.EventuallyEq.trans (ae_restrict_of_ae hUae) (Filter.EventuallyEq.trans ?_ hvu)
    exact (ae_restrict_iff' hQm).2 (Eventually.of_forall fun z hz => hEf z hz.1)
  · calc holderNormOnePlus (1 - (n + 2 : ℝ) / p) Ω (Ioc 0 T) (Icc 0 T) U G
        ≤ holderNormOnePlus (1 - (n + 2 : ℝ) / p) univ univ univ U G :=
          holderNormOnePlus_le_univ _ U G
      _ ≤ CW * w21Norm volume p E.u E.ut E.ux E.uxx := hhol
      _ ≤ CW * (N ^ (1 / p) * E.fnorm q volume) := by
          gcongr; exact w21Norm_le_fnorm hp1 volume E
      _ ≤ CW * (N ^ (1 / p) * (Kx * (N * (Kt * W)))) := by
          gcongr; exact hEb.trans (by gcongr)
      _ = Ctot * W := by simp only [Ctot]; ring

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end

end
