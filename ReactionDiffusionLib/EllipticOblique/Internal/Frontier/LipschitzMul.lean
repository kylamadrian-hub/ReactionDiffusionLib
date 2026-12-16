/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.Vanishing
public import ReactionDiffusionLib.EllipticOblique.IsW2pSobolevOn

/-!
# Lipschitz factors vanishing on `∂Ω` map `W^1_p(Ω)` into `W̊^1_p(Ω)`

Let `Ω ⊆ ℝ^d` be bounded and open, `Ω ≠ ℝ^d`, `1 ≤ p < ∞`. If `φ` is real and Lipschitz on `Ω̄`
with `φ = 0` on `∂Ω`, and `w` is the `L_p(Ω)`-limit (with first derivatives) of functions with
continuous partial derivatives on `Ω`, then `φ w ∈ W̊^1_p(Ω)` (`isW1pZeroOn_lipschitz_mul`). In
particular `φ u`, `φ D_i u ∈ W̊^1_p(Ω)` for `u ∈ W^2_p(Ω)`
(`isW1pZeroOn_lipschitzOn_mul_of_isW2pSobolevOn`).

Proof: extend `φ` to a bounded Lipschitz function `m` on `ℝ^d` (McShane, then truncation);
`|m| ≤ L dist(·, Ωᶜ)` on `Ω`. The mollifications `m_j = ρ_j ⋆ m` are smooth, `|m_j| ≤ K`,
`|D_i m_j| ≤ L`, `m_j → m` everywhere and `D_i m_j → D_i m` almost everywhere (Rademacher's
theorem and the Lebesgue differentiation theorem). The products `m_j v_n` approximate `m w` with
its derivatives `(D_i m) w + m D_i w`, and the vanishing lemma
`isW1pZeroOnWith_of_vanishing` applies. This is the elliptic counterpart of
`ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.VanishingProduct`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, §7.5.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Theorem 3.2
  (Rademacher's theorem) (item number not verified).
-/

@[expose] public section

namespace ReactionDiffusionLib.EllipticOblique.Internal

open MeasureTheory Filter Topology Set Function Metric
open ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
open scoped ENNReal NNReal

variable {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}

/-- A Lipschitz function vanishing on `∂Ω` is bounded by `L dist(·, Ωᶜ)` on `Ω`. -/
theorem abs_le_mul_infDist_of_frontier (hΩu : Ω ≠ univ) {m : EuclideanSpace ℝ (Fin d) → ℝ}
    {L : ℝ≥0} (hm : LipschitzWith L m) (hm0 : ∀ x ∈ frontier Ω, m x = 0)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Ω) : |m x| ≤ L * infDist x Ωᶜ := by
  obtain ⟨y, hy, hxy⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hΩu
  have := hm.dist_le_mul x y
  rwa [hm0 y hy, Real.dist_eq, sub_zero, ← hxy] at this

theorem abs_fderiv_apply_single_le {f : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hf : LipschitzWith L f) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |fderiv ℝ f x (EuclideanSpace.single i 1)| ≤ L := by
  rw [← Real.norm_eq_abs]
  refine ((fderiv ℝ f x).le_opNorm _).trans ?_
  rw [norm_euclideanSingle, mul_one]
  exact norm_fderiv_le_of_lipschitz ℝ hf

/-- **Lipschitz product lemma.** -/
theorem isW1pZeroOn_lipschitz_mul (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (hΩu : Ω ≠ univ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0} (hm : LipschitzWith L m)
    (hm0 : ∀ x ∈ frontier Ω, m x = 0)
    {w : EuclideanSpace ℝ (Fin d) → ℂ} {Dw : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hw : MemLp w p (volume.restrict Ω)) (hDw : ∀ i, MemLp (Dw i) p (volume.restrict Ω))
    {v : ℕ → EuclideanSpace ℝ (Fin d) → ℂ} {v' : ℕ → Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    (hvd : ∀ n i, ∀ x ∈ Ω,
      HasDerivAt (fun s : ℝ => v n (x + s • EuclideanSpace.single i 1)) (v' n i x) 0)
    (hvc : ∀ n, ContinuousOn (v n) Ω) (hv'c : ∀ n i, ContinuousOn (v' n i) Ω)
    (hvw : Tendsto (fun n => eLpNorm (v n - w) p (volume.restrict Ω)) atTop (𝓝 0))
    (hv'w : ∀ i, Tendsto (fun n => eLpNorm (v' n i - Dw i) p (volume.restrict Ω)) atTop
      (𝓝 0)) :
    IsW1pZeroOn p Ω (fun x => (m x : ℂ) * w x) := by
  set μ := volume.restrict Ω with hμ
  have hp0 : p ≠ 0 := (lt_of_lt_of_le zero_lt_one hp1).ne'
  -- truncation: a bounded Lipschitz function equal to `m` on `Ω̄`
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall 0
  set K : ℝ := |m 0| + L * |R| with hK_def
  have hK : 0 ≤ K := by positivity
  set mt : EuclideanSpace ℝ (Fin d) → ℝ := fun x => max (min (m x) K) (-K) with hmt_def
  have hmt : LipschitzWith L mt := (hm.min_const K).max_const (-K)
  have hmtK : ∀ x, |mt x| ≤ K := fun x => by
    rw [abs_le]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩
  have hmt_eq : ∀ x ∈ closure Ω, mt x = m x := fun x hx => by
    have hxR : ‖x‖ ≤ |R| := by
      have := (closure_mono hR) hx
      rw [isClosed_closedBall.closure_eq, mem_closedBall, dist_zero_right] at this
      exact this.trans (le_abs_self R)
    have h1 := hm.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at h1
    have h2 : |m x| ≤ K := by
      have := abs_sub_abs_le_abs_sub (m x) (m 0)
      have h3 : (L : ℝ) * ‖x‖ ≤ L * |R| := mul_le_mul_of_nonneg_left hxR L.2
      linarith
    rw [abs_le] at h2
    simp only [hmt_def]
    rw [min_eq_left h2.2, max_eq_left h2.1]
  have hmt0 : ∀ x ∈ frontier Ω, mt x = 0 := fun x hx => by
    rw [hmt_eq x (frontier_subset_closure hx), hm0 x hx]
  have hmtc : Continuous mt := hmt.continuous
  -- the mollifications
  set mj : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun j => moll j mt with hmj_def
  set Mx : Fin d → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun i x => fderiv ℝ mt x (EuclideanSpace.single i 1) with hMx_def
  have hmjs : ∀ j, ContDiff ℝ (⊤ : ℕ∞) (mj j) := fun j => contDiff_moll hmtc.locallyIntegrable j
  have hmjK : ∀ j x, |mj j x| ≤ K := fun j x => by
    rw [← Real.norm_eq_abs]
    exact norm_moll_le (fun z => by rw [Real.norm_eq_abs]; exact hmtK z) j x
  have hmjL : ∀ j, LipschitzWith L (mj j) := fun j =>
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, dist_eq_norm]
      exact norm_moll_sub_le hmtc (fun x y => by
        rw [← dist_eq_norm, ← dist_eq_norm]; exact hmt.dist_le_mul x y) j x y
  have hDmjL : ∀ j x i, |fderiv ℝ (mj j) x (EuclideanSpace.single i 1)| ≤ L := fun j x i =>
    abs_fderiv_apply_single_le (hmjL j) x i
  have hMxL : ∀ i x, |Mx i x| ≤ L := fun i x => abs_fderiv_apply_single_le hmt x i
  have hMxm : ∀ i, Measurable (Mx i) := fun i => measurable_fderiv_apply_const ℝ mt _
  have hmj : ∀ x, Tendsto (fun j => mj j x) atTop (𝓝 (mt x)) := fun x =>
    tendsto_moll_of_continuous hmtc x
  have hMj : ∀ i, ∀ᵐ x, Tendsto (fun j => fderiv ℝ (mj j) x (EuclideanSpace.single i 1)) atTop
      (𝓝 (Mx i x)) := fun i => by
    refine ae_tendsto_fderiv_moll_dir hmtc (hMxm i).aestronglyMeasurable _ L.2 (fun z s s' => ?_)
      ?_ (C := L) (fun z => by rw [Real.norm_eq_abs]; exact hMxL i z)
    · have := hmt.dist_le_mul (z + s • EuclideanSpace.single i 1)
        (z + s' • EuclideanSpace.single i 1)
      rwa [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
        norm_euclideanSingle, mul_one, Real.norm_eq_abs] at this
    · filter_upwards [hmt.ae_differentiableAt] with z hz
      have hline : HasDerivAt (fun s : ℝ => z + s • EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single i 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
          (EuclideanSpace.single i (1 : ℝ))).const_add z
      have hd : HasFDerivAt mt (fderiv ℝ mt z) (z + (0 : ℝ) • EuclideanSpace.single i 1) := by
        simpa using hz.hasFDerivAt
      exact hd.comp_hasDerivAt (0 : ℝ) hline
  have hmtm : AEStronglyMeasurable mt μ := hmtc.aestronglyMeasurable
  have hDmjc : ∀ j i, Continuous fun x => fderiv ℝ (mj j) x (EuclideanSpace.single i 1) :=
    fun j i => ((hmjs j).continuous_fderiv (by simp)).clm_apply continuous_const
  -- the limit data
  have hF : MemLp (fun x => (mt x : ℂ) * w x) p μ :=
    memLp_ofReal_mul hmtm (ae_of_all _ hmtK) hw
  have hFx : ∀ i, MemLp (fun x => (Mx i x : ℂ) * w x + (mt x : ℂ) * Dw i x) p μ := fun i =>
    (memLp_ofReal_mul (hMxm i).aestronglyMeasurable (ae_of_all _ (hMxL i)) hw).add
      (memLp_ofReal_mul hmtm (ae_of_all _ hmtK) (hDw i))
  have hG : MemLp (fun x => (L : ℝ) * ‖w x‖) p μ := hw.norm.const_mul _
  have hFG : ∀ᵐ x ∂μ, ‖(mt x : ℂ) * w x‖ ≤ infDist x Ωᶜ * ((L : ℝ) * ‖w x‖) := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, ← mul_assoc, mul_comm (infDist x Ωᶜ)]
    exact mul_le_mul_of_nonneg_right (abs_le_mul_infDist_of_frontier hΩu hmt hmt0 hx)
      (norm_nonneg _)
  -- dominated convergence in `j`
  have hA := tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hw (B := K + K)
    (c := fun j z => mj j z - mt z) (fun j => ((hmjs j).continuous.sub hmtc).aestronglyMeasurable)
    (fun j => ae_of_all _ fun z => (abs_sub _ _).trans (add_le_add (hmjK j z) (hmtK z)))
    (ae_of_all _ fun z => by simpa using (hmj z).sub_const (mt z))
  have hB := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp hw (B := L + L)
    (c := fun j z => fderiv ℝ (mj j) z (EuclideanSpace.single i 1) - Mx i z)
    (fun j => ((hDmjc j i).aestronglyMeasurable.sub (hMxm i).aestronglyMeasurable))
    (fun j => ae_of_all _ fun z => (abs_sub _ _).trans (add_le_add (hDmjL j z i) (hMxL i z)))
    (by filter_upwards [ae_restrict_of_ae (hMj i)] with z hz; simpa using hz.sub_const (Mx i z))
  have hC := fun i => tendsto_eLpNorm_mul_of_tendsto_zero_ae hp0 hp (hDw i) (B := K + K)
    (c := fun j z => mj j z - mt z) (fun j => ((hmjs j).continuous.sub hmtc).aestronglyMeasurable)
    (fun j => ae_of_all _ fun z => (abs_sub _ _).trans (add_le_add (hmjK j z) (hmtK z)))
    (ae_of_all _ fun z => by simpa using (hmj z).sub_const (mt z))
  have hvw' : ∀ B : ℝ, Tendsto (fun n => ENNReal.ofReal B * eLpNorm (v n - w) p μ) atTop
      (𝓝 0) := fun B => by
    simpa using ENNReal.Tendsto.const_mul hvw (Or.inr ENNReal.ofReal_ne_top)
  have hv'w' : ∀ i, Tendsto (fun n => ENNReal.ofReal K * eLpNorm (v' n i - Dw i) p μ) atTop
      (𝓝 0) := fun i => by
    simpa using ENNReal.Tendsto.const_mul (hv'w i) (Or.inr ENNReal.ofReal_ne_top)
  have hvm : ∀ n, AEStronglyMeasurable (v n) μ := fun n =>
    (hvc n).aestronglyMeasurable hΩ.measurableSet
  have hv'm : ∀ n i, AEStronglyMeasurable (v' n i) μ := fun n i =>
    (hv'c n i).aestronglyMeasurable hΩ.measurableSet
  have happrox : ∀ N : ℕ, ∃ j n : ℕ,
      eLpNorm ((fun x => (mj j x : ℂ) * v n x) - fun x => (mt x : ℂ) * w x) p μ ≤
        4 * (N : ℝ≥0∞)⁻¹ ∧
      ∀ i, eLpNorm ((fun x => (fderiv ℝ (mj j) x (EuclideanSpace.single i 1) : ℂ) * v n x +
        (mj j x : ℂ) * v' n i x) - fun x => (Mx i x : ℂ) * w x + (mt x : ℂ) * Dw i x) p μ ≤
        4 * (N : ℝ≥0∞)⁻¹ := by
    intro N
    set q : ℝ≥0∞ := (N : ℝ≥0∞)⁻¹ with hq_def
    have hq : 0 < q := pos_iff_ne_zero.2 (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top N))
    obtain ⟨j, hjA, hjB, hjC⟩ := ((ENNReal.tendsto_nhds_zero.1 hA q hq).and
      ((eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hB i) q hq).and
        (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hC i) q hq))).exists
    obtain ⟨n, hn1, hn2, hn3⟩ := ((ENNReal.tendsto_nhds_zero.1 (hvw' K) q hq).and
      ((ENNReal.tendsto_nhds_zero.1 (hvw' L) q hq).and
        (eventually_all.2 fun i => ENNReal.tendsto_nhds_zero.1 (hv'w' i) q hq))).exists
    have hmjC : Continuous fun z => (mj j z : ℂ) :=
      Complex.continuous_ofReal.comp (hmjs j).continuous
    refine ⟨j, n, ?_, fun i => ?_⟩
    · have hsplit : (fun x => (mj j x : ℂ) * v n x) - (fun x => (mt x : ℂ) * w x) =
          (fun z => (mj j z : ℂ) * (v n - w) z) + fun z => ((mj j z - mt z : ℝ) : ℂ) * w z := by
        funext z; simp only [Pi.sub_apply, Pi.add_apply]; push_cast; ring
      rw [hsplit]
      have h1 : eLpNorm (fun z => (mj j z : ℂ) * (v n - w) z) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le hK
          (hmjC.aestronglyMeasurable.mul ((hvm n).sub hw.aestronglyMeasurable))
          (ae_of_all _ fun z => hmjK j z)).trans hn1
      calc _ ≤ q + q := (eLpNorm_add_le hp1).trans (add_le_add h1 hjA)
        _ ≤ 4 * q := by
            rw [← two_mul]
            exact mul_le_mul_of_nonneg_right (by norm_num) zero_le
    · have hsplit : ((fun x => (fderiv ℝ (mj j) x (EuclideanSpace.single i 1) : ℂ) * v n x +
          (mj j x : ℂ) * v' n i x) - fun x => (Mx i x : ℂ) * w x + (mt x : ℂ) * Dw i x) =
          (fun z => (mj j z : ℂ) * (v' n i - Dw i) z) +
            (fun z => ((mj j z - mt z : ℝ) : ℂ) * Dw i z) +
            (fun z => (fderiv ℝ (mj j) z (EuclideanSpace.single i 1) : ℂ) * (v n - w) z) +
            fun z => ((fderiv ℝ (mj j) z (EuclideanSpace.single i 1) - Mx i z : ℝ) : ℂ) *
              w z := by
        funext z; simp only [Pi.add_apply, Pi.sub_apply]; push_cast; ring
      rw [hsplit]
      have e1 : eLpNorm (fun z => (mj j z : ℂ) * (v' n i - Dw i) z) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le hK
          (hmjC.aestronglyMeasurable.mul ((hv'm n i).sub (hDw i).aestronglyMeasurable))
          (ae_of_all _ fun z => hmjK j z)).trans (hn3 i)
      have e3 : eLpNorm (fun z => (fderiv ℝ (mj j) z (EuclideanSpace.single i 1) : ℂ) *
          (v n - w) z) p μ ≤ q :=
        (eLpNorm_ofReal_mul_le L.2
          ((Complex.continuous_ofReal.comp (hDmjc j i)).aestronglyMeasurable.mul
            ((hvm n).sub hw.aestronglyMeasurable)) (ae_of_all _ fun z => hDmjL j z i)).trans hn2
      calc _ ≤ q + q + q + q := (eLpNorm_add4_le hp1 _ _ _ _).trans
            (add_le_add (add_le_add (add_le_add e1 (hjC i)) e3) (hjB i))
        _ = 4 * q := by ring
  choose J Nn hJ1 hJ2 using happrox
  have hlim : Tendsto (fun n : ℕ => 4 * (n : ℝ≥0∞)⁻¹) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.const_mul ENNReal.tendsto_inv_nat_nhds_zero
      (Or.inr ENNReal.ofNat_ne_top)
  have hW := isW1pZeroOnWith_of_vanishing hΩ hΩb (nonempty_compl.2 hΩu) hp1 hp hF hFx hG hFG
    (φ := fun N x => (mj (J N) x : ℂ) * v (Nn N) x)
    (φ' := fun N i x => (fderiv ℝ (mj (J N)) x (EuclideanSpace.single i 1) : ℂ) * v (Nn N) x +
      (mj (J N) x : ℂ) * v' (Nn N) i x)
    (fun N i x hx => by
      set e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
      have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
      have hd : HasFDerivAt (mj (J N)) (fderiv ℝ (mj (J N)) x) (x + (0 : ℝ) • e) := by
        simpa using ((hmjs (J N)).differentiable (by simp) x).hasFDerivAt
      have h1 := (hd.comp_hasDerivAt (0 : ℝ) hline).ofReal_comp.mul (hvd (Nn N) i x hx)
      convert h1 using 1
      · rfl
      · simp [e])
    (fun N => (Complex.continuous_ofReal.comp (hmjs (J N)).continuous).continuousOn.mul
      (hvc (Nn N)))
    (fun N i => ((Complex.continuous_ofReal.comp (hDmjc (J N) i)).continuousOn.mul
      (hvc (Nn N))).add
      ((Complex.continuous_ofReal.comp (hmjs (J N)).continuous).continuousOn.mul
        (hv'c (Nn N) i)))
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun N => bot_le) hJ1)
    (fun i => tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun N => bot_le) fun N => hJ2 N i)
  refine IsW1pZeroOn.congr_ae (hW.isW1pZeroOn hF hFx) ?_
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
  rw [hmt_eq x (subset_closure hx)]

/-- **Lemma E.** For `u ∈ W^2_p(Ω)` and `φ` Lipschitz on `Ω̄` with `φ = 0` on `∂Ω`:
`φ u ∈ W̊^1_p(Ω)` and `φ D_i u ∈ W̊^1_p(Ω)`. -/
theorem isW1pZeroOn_lipschitzOn_mul_of_isW2pSobolevOn (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (hΩu : Ω ≠ univ) {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} {L : ℝ≥0}
    (hφ : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |φ x - φ y| ≤ L * dist x y)
    (hφ0 : ∀ x ∈ frontier Ω, φ x = 0) {u : EuclideanSpace ℝ (Fin d) → ℂ}
    {Du : Fin d → EuclideanSpace ℝ (Fin d) → ℂ}
    {D2u : Fin d → Fin d → EuclideanSpace ℝ (Fin d) → ℂ} (hu : IsW2pSobolevOn p Ω u Du D2u) :
    IsW1pZeroOn p Ω (fun x => (φ x : ℂ) * u x) ∧
      ∀ i, IsW1pZeroOn p Ω (fun x => (φ x : ℂ) * Du i x) := by
  have hlipOn : LipschitzOnWith L φ (closure Ω) :=
    LipschitzOnWith.of_dist_le_mul fun x hx y hy => by
      rw [Real.dist_eq]; exact hφ x hx y hy
  obtain ⟨m, hm, hmφ⟩ := hlipOn.extend_real
  have hm0 : ∀ x ∈ frontier Ω, m x = 0 := fun x hx => by
    rw [← hmφ (frontier_subset_closure hx), hφ0 x hx]
  have hcongr : ∀ w : EuclideanSpace ℝ (Fin d) → ℂ,
      (fun x => (m x : ℂ) * w x) =ᵐ[volume.restrict Ω] fun x => (φ x : ℂ) * w x := fun w => by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hx
    rw [← hmφ (subset_closure hx)]
  obtain ⟨hu0, hDu, hD2u, v, vx, vxx, hwit, -, h1, h2, h3⟩ := hu
  refine ⟨IsW1pZeroOn.congr_ae (isW1pZeroOn_lipschitz_mul hΩ hΩb hΩu hp1 hp hm hm0 hu0 hDu
    (fun n i x hx => (hwit n).1 i x hx) (fun n => (hwit n).2.2.1.2.1)
    (fun n i => ((hwit n).2.2.2.1 i).2.1) h1 h2) (hcongr u), fun i => ?_⟩
  exact IsW1pZeroOn.congr_ae (isW1pZeroOn_lipschitz_mul hΩ hΩb hΩu hp1 hp hm hm0 (hDu i)
    (fun j => hD2u i j) (v := fun n => vx n i) (v' := fun n j => vxx n i j)
    (fun n j x hx => (hwit n).2.1 i j x hx) (fun n => ((hwit n).2.2.2.1 i).2.1)
    (fun n j => ((hwit n).2.2.2.2 i j).2.1) (h2 i) (h3 i)) (hcongr (Du i))

end ReactionDiffusionLib.EllipticOblique.Internal

end
