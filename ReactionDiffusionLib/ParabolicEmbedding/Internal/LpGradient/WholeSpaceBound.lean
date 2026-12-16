/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.CutoffBound
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.LpGradient.Localize
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.W21NormBound
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Mollify
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# The whole-space `L^q` bounds for `W^{2,1}_p(ℝⁿ⁺¹)`, `p > 1` (internal)

For `n ≥ 1` and `1 < p`:

* `wholeSpaceGradBound_of_one_lt`: for `p < n + 2` and `q = (n+2)p/(n+2−p)`,
  `‖D_i u‖_{L^q(ℝⁿ⁺¹)} ≤ C ‖u‖_{W^{2,1}_p(ℝⁿ⁺¹)}` (`WholeSpaceGradBound n p q`);
* `wholeSpaceLpBound_of_one_lt`: for `p < (n+2)/2` and `q = (n+2)p/(n+2−2p)`,
  `‖u‖_{L^q(ℝⁿ⁺¹)} ≤ C ‖u‖_{W^{2,1}_p(ℝⁿ⁺¹)}` (`WholeSpaceLpBound n p q`).

The mollifications `u_k = u ⋆ ρ_k` are smooth, their derivatives are the mollifications of the
weak derivatives (`dirD_mollify`), so `heatOp u_k = (u_t − Σ_j D_jD_j u) ⋆ ρ_k` and
`‖heatOp u_k‖_p ≤ ‖u_t‖_p + Σ_j ‖D_jD_j u‖_p` (mollification is an `L^p` contraction). The bounds
of `CutoffBound.lean` apply to `u_k`; Fatou's lemma along an almost everywhere convergent
subsequence passes them to `u`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968, Ch. II, Lemma 3.3, p. 80.
* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Theorem 2.3, p. 29.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.LpGradient

open MeasureTheory Set Filter TauCeti
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal NNReal Topology ContDiff

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-! ### Mollification of weak derivatives -/

theorem contDiff_mollify_three (k : ℕ) {f : 𝕏 → ℂ} (hf : LocallyIntegrable f volume) :
    ContDiff ℝ 3 (mollify volume k f) :=
  (molBump k).hasCompactSupport_normed.contDiff_convolution_right (n := 3) _ hf
    (molBump k).contDiff_normed

theorem opens_interior_univ_eq :
    ((⟨interior (univ : Set 𝕏), isOpen_interior⟩ : TopologicalSpace.Opens 𝕏) : Set 𝕏) = univ :=
  interior_univ

/-- The classical derivative of a mollification is the mollification of the weak derivative. -/
theorem dirD_mollify (k : ℕ) {f f' : 𝕏 → ℂ} {a : 𝕏} (hf : LocallyIntegrable f volume)
    (h : HasWeakLineDerivOn volume ⟨interior univ, isOpen_interior⟩ f f' a) :
    dirD a (mollify volume k f) = mollify volume k f' := by
  funext z
  have hd : DifferentiableAt ℝ (mollify volume k f) z :=
    (contDiff_mollify_three k hf).differentiable (by norm_num) z
  exact (hd.hasFDerivAt.hasLineDerivAt a).unique
    (hasLineDerivAt_mollify volume k opens_interior_univ_eq h hf z)

/-- Mollification is an `L^p` contraction, `1 ≤ p < ∞`. -/
theorem eLpNorm_mollify_le {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ⊤) (k : ℕ) {f : 𝕏 → ℂ}
    (hf : MemLp f p volume) : eLpNorm (mollify volume k f) p volume ≤ eLpNorm f p volume := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  rw [mollify_eq]
  exact eLpNorm_normed_convolution_le hp (molBump k) hf

/-- The data of a weak `W^{2,1}_p(ℝⁿ⁺¹)` function, mollified. -/
theorem mollify_data {p : ℝ≥0} (hp : 1 ≤ p) {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21pSobolev (p : ℝ) univ u ut ux uxx) (k : ℕ) :
    ContDiff ℝ 3 (mollify volume k u) ∧ MemLp (mollify volume k u) p volume ∧
      (∀ j, dirD (eX j) (mollify volume k u) = mollify volume k (ux j)) ∧
      (∀ j, MemLp (mollify volume k (ux j)) p volume) ∧
      eLpNorm (heatOp (mollify volume k u)) p volume ≤
        eLpNorm ut p volume + ∑ j, eLpNorm (uxx j j) p volume := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  simp only [Measure.restrict_univ, ENNReal.ofReal_coe_nnreal] at hu hux huxx hut
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp
  have : Fact ((1 : ℝ≥0∞) ≤ p) := ⟨hp1⟩
  have hli : ∀ {f : 𝕏 → ℂ}, MemLp f p volume → LocallyIntegrable f volume :=
    fun hf => hf.locallyIntegrable hp1
  have hmol : ∀ {f : 𝕏 → ℂ}, MemLp f p volume → MemLp (mollify volume k f) p volume :=
    fun hf => memLp_mollify volume ENNReal.coe_ne_top k hf
  have hD : ∀ j, dirD (eX j) (mollify volume k u) = mollify volume k (ux j) := fun j =>
    dirD_mollify k (hli hu) (hdu j)
  have hDD : ∀ j, dirD (eX j) (dirD (eX j) (mollify volume k u)) =
      mollify volume k (uxx j j) := fun j => by
    rw [hD j]; exact dirD_mollify k (hli (hux j)) (hdux j j)
  have hT : dirD eT (mollify volume k u) = mollify volume k ut := dirD_mollify k (hli hu) hdt
  refine ⟨contDiff_mollify_three k (hli hu), hmol hu, hD, fun j => hmol (hux j), ?_⟩
  have hH : heatOp (mollify volume k u) =
      mollify volume k ut - ∑ j, mollify volume k (uxx j j) := by
    funext z
    simp only [heatOp, lapX, hDD, hT, Pi.sub_apply, Finset.sum_apply]
  have hcm : ∀ {f : 𝕏 → ℂ}, MemLp f p volume →
      AEStronglyMeasurable (mollify volume k f) volume := fun hf => (hmol hf).aestronglyMeasurable
  rw [hH]
  refine (eLpNorm_sub_le hp1).trans
    (add_le_add (eLpNorm_mollify_le hp1 ENNReal.coe_ne_top k hut) ?_)
  refine (eLpNorm_sum_le hp1).trans ?_
  exact Finset.sum_le_sum fun j _ => eLpNorm_mollify_le hp1 ENNReal.coe_ne_top k (huxx j j)

/-- Fatou's lemma along a subsequence: a uniform bound for the mollifications passes to the
limit. -/
theorem eLpNorm_le_of_mollify_le {p q : ℝ≥0∞} (hp0 : p ≠ 0) (hp1 : 1 ≤ p) (hp : p ≠ ⊤)
    {f : 𝕏 → ℂ} (hf : MemLp f p volume) {M : ℝ≥0∞}
    (hb : ∀ k, eLpNorm (mollify volume k f) q volume ≤ M) : eLpNorm f q volume ≤ M := by
  have : Fact (1 ≤ p) := ⟨hp1⟩
  have hmeas : ∀ k, AEStronglyMeasurable (mollify volume k f) volume := fun k =>
    (memLp_mollify volume hp k hf).aestronglyMeasurable
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hp0
    (tendsto_eLpNorm_mollify_sub volume hp hf)).exists_seq_tendsto_ae
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall fun k => hb (ns k))
    (fun k => hmeas (ns k)) hf.aestronglyMeasurable hns

/-! ### The whole-space bounds -/

theorem eLpNorm_ux_le_of_isW21 (hn : 0 < n) {p q : ℝ≥0} (hp : 1 < p) (hq : q ≠ 0)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 1 / (n + 2 : ℝ)) :
    ∃ C : ℝ≥0, ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
      IsW21pSobolev (p : ℝ) univ u ut ux uxx → ∀ i,
        eLpNorm (ux i) q volume ≤
          C * (eLpNorm ut p volume + ∑ j, eLpNorm (uxx j j) p volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_dirD_le_of_memLp hn hp hq hpq
  refine ⟨C, fun u ut ux uxx h i => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hux : MemLp (ux i) p volume := by
    have := h.2.1 i
    simpa only [Measure.restrict_univ, ENNReal.ofReal_coe_nnreal] using this
  refine eLpNorm_le_of_mollify_le (by exact_mod_cast (zero_lt_one.trans hp).ne') hp1
    ENNReal.coe_ne_top hux fun k => ?_
  obtain ⟨hc, hm, hD, hDm, hH⟩ := mollify_data hp.le h k
  rw [← hD i]
  exact (hC _ hc hm (fun j => by rw [hD j]; exact hDm j) i).trans (by gcongr)

theorem eLpNorm_u_le_of_isW21 (hn : 0 < n) {p q : ℝ≥0} (hp : 1 < p) (hq : q ≠ 0)
    (hpq : (q : ℝ)⁻¹ = (p : ℝ)⁻¹ - 2 / (n + 2 : ℝ)) :
    ∃ C : ℝ≥0, ∀ (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ) (uxx : Fin n → Fin n → 𝕏 → ℂ),
      IsW21pSobolev (p : ℝ) univ u ut ux uxx →
        eLpNorm u q volume ≤
          C * (eLpNorm ut p volume + ∑ j, eLpNorm (uxx j j) p volume) := by
  obtain ⟨C, hC⟩ := eLpNorm_le_heatOp_of_memLp hn hp hq hpq
  refine ⟨C, fun u ut ux uxx h => ?_⟩
  have hp1 : (1 : ℝ≥0∞) ≤ p := by exact_mod_cast hp.le
  have hu : MemLp u p volume := by
    have := h.1
    simpa only [Measure.restrict_univ, ENNReal.ofReal_coe_nnreal] using this
  refine eLpNorm_le_of_mollify_le (by exact_mod_cast (zero_lt_one.trans hp).ne') hp1
    ENNReal.coe_ne_top hu fun k => ?_
  obtain ⟨hc, hm, hD, hDm, hH⟩ := mollify_data hp.le h k
  exact (hC _ (hc.of_le (by norm_num)) hm (fun j => by rw [hD j]; exact hDm j)).trans
    (by gcongr)

/-- `‖u_t‖_p + Σ_j ‖D_jD_j u‖_p ≤ (n + 1) ‖u‖_{W^{2,1}_p}`. -/
theorem sum_eLpNorm_le_w21Norm {p : ℝ} (hp : 0 < p) (u ut : 𝕏 → ℂ) (ux : Fin n → 𝕏 → ℂ)
    (uxx : Fin n → Fin n → 𝕏 → ℂ) :
    eLpNorm ut (ENNReal.ofReal p) volume + ∑ j, eLpNorm (uxx j j) (ENNReal.ofReal p) volume ≤
      ((n : ℝ≥0) + 1 : ℝ≥0) * w21Norm volume p u ut ux uxx := by
  calc eLpNorm ut (ENNReal.ofReal p) volume + ∑ j, eLpNorm (uxx j j) (ENNReal.ofReal p) volume
      ≤ w21Norm volume p u ut ux uxx + ∑ _j : Fin n, w21Norm volume p u ut ux uxx :=
        add_le_add (eLpNorm_ut_le_w21Norm hp) (Finset.sum_le_sum fun j _ =>
          eLpNorm_uxx_le_w21Norm_of_le hp le_rfl)
    _ = ((n : ℝ≥0) + 1 : ℝ≥0) * w21Norm volume p u ut ux uxx := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring

/-- **The whole-space gradient bound for `p > 1`.** -/
theorem wholeSpaceGradBound_of_one_lt (hn : 0 < n) {p : ℝ} (hp : 1 < p) (hpn : p < n + 2) :
    WholeSpaceGradBound n p ((n + 2) * p / (n + 2 - p)) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < (n : ℝ) + 2 - p := by linarith
  set q : ℝ := (n + 2) * p / (n + 2 - p)
  have hq0 : 0 < q := by positivity
  obtain ⟨C, hC⟩ := eLpNorm_ux_le_of_isW21 (n := n) hn (p := p.toNNReal) (q := q.toNNReal)
    (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0.le]; simpa using hp)
    (by simpa using hq0)
    (by rw [Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ hp0.le]; simp only [q]; field_simp)
  refine ⟨C * ((n : ℝ≥0) + 1), fun u ut ux uxx h i => ?_⟩
  rw [← Real.coe_toNNReal _ hp0.le] at h
  have h1 := hC u ut ux uxx h i
  change eLpNorm (ux i) (ENNReal.ofReal q) volume ≤ _
  refine h1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact sum_eLpNorm_le_w21Norm hp0 u ut ux uxx

/-- **The whole-space `L^q` bound for `p > 1`.** -/
theorem wholeSpaceLpBound_of_one_lt (hn : 0 < n) {p : ℝ} (hp : 1 < p) (hpn : p < (n + 2) / 2) :
    WholeSpaceLpBound n p ((n + 2) * p / (n + 2 - 2 * p)) := by
  have hp0 : 0 < p := by linarith
  have hd : 0 < (n : ℝ) + 2 - 2 * p := by linarith
  set q : ℝ := (n + 2) * p / (n + 2 - 2 * p)
  have hq0 : 0 < q := by positivity
  obtain ⟨C, hC⟩ := eLpNorm_u_le_of_isW21 (n := n) hn (p := p.toNNReal) (q := q.toNNReal)
    (by rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hp0.le]; simpa using hp)
    (by simpa using hq0)
    (by rw [Real.coe_toNNReal _ hq0.le, Real.coe_toNNReal _ hp0.le]; simp only [q]; field_simp)
  refine ⟨C * ((n : ℝ≥0) + 1), fun u ut ux uxx h => ?_⟩
  rw [← Real.coe_toNNReal _ hp0.le] at h
  have h1 := hC u ut ux uxx h
  change eLpNorm u (ENNReal.ofReal q) volume ≤ _
  refine h1.trans ?_
  rw [ENNReal.coe_mul, mul_assoc]
  gcongr
  exact sum_eLpNorm_le_w21Norm hp0 u ut ux uxx

/-- Non-vacuity: the hypotheses of `wholeSpaceGradBound_of_one_lt` and
`wholeSpaceLpBound_of_one_lt` hold for `n = 1`, `p = 5/4` (`q = 15/7`, resp. `q = 3`). -/
theorem wholeSpaceBounds_one_five_fourths :
    WholeSpaceGradBound 1 (5 / 4) (((1 : ℕ) + 2) * (5 / 4) / ((1 : ℕ) + 2 - 5 / 4)) ∧
      WholeSpaceLpBound 1 (5 / 4) (((1 : ℕ) + 2) * (5 / 4) / ((1 : ℕ) + 2 - 2 * (5 / 4))) :=
  ⟨wholeSpaceGradBound_of_one_lt one_pos (by norm_num) (by norm_num),
    wholeSpaceLpBound_of_one_lt one_pos (by norm_num) (by norm_num)⟩

end ReactionDiffusionLib.ParabolicEmbedding.LpGradient

end

end
