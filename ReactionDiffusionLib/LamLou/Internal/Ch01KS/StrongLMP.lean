/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalLMP
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.MollifyClassical
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.OperatorConvergence
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# The parabolic local maximum principle for strong subsolutions (internal)

`classical_lmp` passed to strong subsolutions `u ∈ W^{2,1}_{n+1}(Q)` of
`u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u ≤ f` (Lam–Lou, Theorem 1.2.7, "in the strong sense"), on a
closed cylinder `B̄_{R'}(x₀) × [t₁, t₁ + R'²]` inside the open set `Q`. The mollifications `ū_k`
of the zero extension are `C²` (`mollify_classical`), the classical estimate applies to them with
right side `g_k = L ū_k`, and:

* `‖(ū_k)⁺‖_{L^q} ≤ LpAddConst q (‖u⁺‖_{L^q(Q)} + ‖ū_k − u‖_{L^q(O')})`, and the last norm tends
  to `0` (`L^{n+1}` convergence on a set of finite measure);
* `‖g_k⁺‖_{L^{n+1}} ≤ ‖f‖_{L^{n+1}(Q)} + ‖L ū_k − L u‖_{L^{n+1}(O')}`, since `L u ≤ f` a.e.,
  and the last norm tends to `0` (`tendsto_eLpNorm_operator_mollify`);
* `ū_k → u` a.e. along a subsequence.

The coefficients are only assumed a.e. strongly measurable and bounded (no continuity).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.strong_lmp_cyl`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, proof of Theorem 1.3, p. 156 (approximation).
* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7, p. 13.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `(∫_S ((h)⁺)^q)^{1/q} = ‖h⁺‖_{L^q(S)}` for `q > 0`. -/
theorem lintegral_posPart_rpow_eq_eLpNorm {S : Set (𝔼 × ℝ)} {h : 𝔼 × ℝ → ℝ} {q : ℝ}
    (hq : 0 < q) (hh : AEStronglyMeasurable h (volume.restrict S)) :
    (∫⁻ z in S, ENNReal.ofReal (max (h z) 0 ^ q)) ^ ((1 : ℝ) / q) =
      eLpNorm (fun z => max (h z) 0) (ENNReal.ofReal q) (volume.restrict S) := by
  have hm : AEStronglyMeasurable (fun z => max (h z) 0) (volume.restrict S) :=
    (continuous_id.max continuous_const).comp_aestronglyMeasurable hh
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hm,
    ENNReal.toReal_ofReal hq.le]
  congr 1
  refine lintegral_congr fun z => ?_
  rw [Real.eNorm_eq_ofReal (le_max_right _ _), ENNReal.ofReal_rpow_of_nonneg
    (le_max_right _ _) hq.le]

/-- The natural-power version, `(∫_S ((h)⁺)^{m+1})^{1/(m+1)} = ‖h⁺‖_{L^{m+1}(S)}`. -/
theorem lintegral_posPart_pow_eq_eLpNorm {S : Set (𝔼 × ℝ)} {h : 𝔼 × ℝ → ℝ} (m : ℕ)
    (hh : AEStronglyMeasurable h (volume.restrict S)) :
    (∫⁻ z in S, ENNReal.ofReal (max (h z) 0 ^ (m + 1))) ^ ((1 : ℝ) / (m + 1)) =
      eLpNorm (fun z => max (h z) 0) (ENNReal.ofReal ((m : ℝ) + 1)) (volume.restrict S) := by
  have h1 := lintegral_posPart_rpow_eq_eLpNorm (S := S) (h := h) (q := (m : ℝ) + 1)
    (by positivity) hh
  rw [← h1]
  congr 2
  funext z
  rw [← Real.rpow_natCast]
  push_cast
  rfl

/-- `‖ ‖f‖ ‖_{L^p} ≤ ‖f‖_{L^p}` without measurability of `f` (the right side is `∞` otherwise). -/
theorem eLpNorm_norm_le {S : Set (𝔼 × ℝ)} (f : 𝔼 × ℝ → ℝ) (p : ℝ≥0∞) :
    eLpNorm (fun z => ‖f z‖) p (volume.restrict S) ≤ eLpNorm f p (volume.restrict S) := by
  by_cases hf : AEStronglyMeasurable f (volume.restrict S)
  · rw [eLpNorm_norm f hf]
  · rw [eLpNorm_of_not_aestronglyMeasurable hf]; exact le_top

/-- **The local maximum principle for strong subsolutions on a closed cylinder.** For `0 < n`,
`λ > 0`, `R₀ > 0`, `j ∈ ℕ`, `0 < r' < 1`, `q = (n + 1)/(j + 1)`, there is `C₁ > 0` such that: if
`Q` is open, `B̄_R(x₀) × [t₁, t₁ + R²] ⊆ Q`, `0 < R ≤ R₀`, the coefficients are a.e. strongly
measurable on `Q` with `λ‖ξ‖² ≤ aξ·ξ` and `|aᵢₖ|, ‖b‖, |c| ≤ Λ` on `Q`, and `u` is a strong
subsolution `u_t − aⁱʲ D_{ij}u − bⁱ D_i u − c u ≤ f` with `u ∈ W^{2,1}_{n+1}(Q)`, then for almost
every `X ∈ B_{r'R}(x₀) × (t₁ + R² − (r'R)², t₁ + R²]`:
`u(X) ≤ C₁ (R^{−(n+2)/q} ‖u⁺‖_{L^q(Q)} + R^{n/(n+1)} ‖f‖_{L^{n+1}(Q)})`. -/
theorem strong_lmp_cyl (hn : 0 < n) {lam Λ R₀ r' : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀) (j : ℕ)
    (hr0 : 0 < r') (hr1 : r' < 1) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (R t₁ : ℝ) (x₀ : 𝔼) (Q : Set (𝔼 × ℝ))
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (c f u : 𝔼 × ℝ → ℝ),
      0 < R → R ≤ R₀ → IsOpen Q → closedBall x₀ R ×ˢ Icc t₁ (t₁ + R ^ 2) ⊆ Q →
      (∀ X ∈ Q, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q)) →
      AEStronglyMeasurable c (volume.restrict Q) →
      LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q a b c f u →
      ∀ᵐ X ∂(volume.restrict
          (ball x₀ (r' * R) ×ˢ Ioc (t₁ + R ^ 2 - (r' * R) ^ 2) (t₁ + R ^ 2))),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal (R ^ (-((n : ℝ) + 2) / (((n : ℝ) + 1) / (j + 1)))) *
              eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal (((n : ℝ) + 1) / (j + 1)))
                (volume.restrict Q) +
            ENNReal.ofReal (R ^ ((n : ℝ) / (n + 1))) *
              eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q)) := by
  obtain ⟨C, hC, hcl⟩ := classical_lmp (Λ := Λ) hn hlam hR₀ j hr0 hr1
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  have hqle : q ≤ (n : ℝ) + 1 := by
    rw [hq, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set Lc := ENNReal.LpAddConst (ENNReal.ofReal q) with hLcdef
  have hLc : Lc ≠ ⊤ := (ENNReal.LpAddConst_lt_top _).ne
  refine ⟨C * (Lc.toReal + 1), by positivity, ?_⟩
  intro R t₁ x₀ Q a b c f u hR hRR₀ hQ hCylQ hell hbd ham hbm hcm hsub
  obtain ⟨ut, ux, uxx, hW, hineq⟩ := hsub
  have hp1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hQi : interior Q = Q := hQ.interior_eq
  set Cyl := closedBall x₀ R ×ˢ Icc t₁ (t₁ + R ^ 2) with hCyl
  set O' := ball x₀ R ×ˢ Ioc t₁ (t₁ + R ^ 2) with hO'
  set Reg := ball x₀ (r' * R) ×ˢ Ioc (t₁ + R ^ 2 - (r' * R) ^ 2) (t₁ + R ^ 2) with hReg
  have hO'Cyl : O' ⊆ Cyl := prod_mono ball_subset_closedBall Ioc_subset_Icc_self
  have hO'Q : O' ⊆ interior Q := by rw [hQi]; exact hO'Cyl.trans hCylQ
  have hO'm : MeasurableSet O' := measurableSet_ball.prod measurableSet_Ioc
  have hRegO' : Reg ⊆ O' := by
    refine prod_mono (ball_subset_ball (by nlinarith)) fun t ht => ⟨?_, ht.2⟩
    have h1 : r' * R < R := by nlinarith
    have h2 : 0 < r' * R := by positivity
    have : (r' * R) ^ 2 < R ^ 2 := by nlinarith
    linarith [ht.1]
  have hRegm : MeasurableSet Reg := measurableSet_ball.prod measurableSet_Ioc
  -- room for the mollifier
  have hCylc : IsCompact Cyl := (isCompact_closedBall x₀ R).prod isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ := hCylc.exists_cthickening_subset_open hQ hCylQ
  set K : ℕ := ⌈2 / δ⌉₊ with hK
  have hgood : ∀ k, K ≤ k → ∀ X ∈ Cyl, closedBall X (2 / ((k : ℝ) + 1)) ⊆ interior Q := by
    intro k hk X hX
    rw [hQi]
    refine (closedBall_subset_closedBall ?_).trans
      ((closedBall_subset_cthickening hX δ).trans hthick)
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 / δ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  -- the fields
  obtain ⟨hu, hux, huxx, hut, -, -, -⟩ := isW21pSobolev_re hW
  obtain ⟨-, htu, -, -, -⟩ := strong_mollify hp1 hW
  set U : ℕ → 𝔼 × ℝ → ℝ := fun k => mollify volume k ((interior Q).indicator u) with hUdef
  set G : ℕ → 𝔼 × ℝ → ℝ := fun k X =>
    mollify volume k ((interior Q).indicator ut) X -
      ∑ i, ∑ l, a X i l * mollify volume k ((interior Q).indicator (uxx i l)) X -
      ∑ i, b X i * mollify volume k ((interior Q).indicator (ux i)) X -
      c X * mollify volume k ((interior Q).indicator u) X with hGdef
  set Lu : 𝔼 × ℝ → ℝ := fun X =>
    ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X - c X * u X with hLu
  set g : ℕ → 𝔼 → ℝ → ℝ := fun k x t =>
    deriv (fun τ => U k (x, τ)) t -
      ∑ i, ∑ l, a (x, t) i l * fderiv ℝ (fderiv ℝ (fun y => U k (y, t))) x
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) -
      ∑ i, b (x, t) i * fderiv ℝ (fun y => U k (y, t)) x (EuclideanSpace.single i 1) -
      c (x, t) * U k (x, t) with hgdef
  have hgG : ∀ k, K ≤ k → ∀ z ∈ Cyl, g k z.1 z.2 = G k z := by
    intro k hk z hz
    obtain ⟨-, hmc⟩ := mollify_classical hp1 hW k
    obtain ⟨h1, h2, h3⟩ := hmc z.1 z.2 (hgood k hk z hz)
    simp only [hgdef, hGdef, hUdef, h1, h2, h3]
  -- measurability on `O'`
  have hres : volume.restrict O' ≤ volume.restrict Q :=
    Measure.restrict_mono (hO'Q.trans interior_subset) le_rfl
  have hloc {w : 𝔼 × ℝ → ℝ} (hw : MemLp w (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q))
      (k : ℕ) : Continuous (mollify volume k ((interior Q).indicator w)) := by
    have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    exact continuous_mollify volume k
      (((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
        (hw.mono_measure (Measure.restrict_mono interior_subset le_rfl))).locallyIntegrable hp1')
  have hGm : ∀ k, AEStronglyMeasurable (G k) (volume.restrict O') := by
    intro k
    have ha' := fun i l => (ham i l).mono_measure hres
    have hb' := fun i => (hbm i).mono_measure hres
    have hc' := hcm.mono_measure hres
    refine (((hloc hut k).aestronglyMeasurable.sub ?_).sub ?_).sub
      (hc'.mul (hloc hu k).aestronglyMeasurable)
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
        fun l _ => (ha' i l).mul (hloc (huxx i l) k).aestronglyMeasurable
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hb' i).mul (hloc (hux i) k).aestronglyMeasurable
  -- the classical estimate for `ū_k`
  set α : ℝ := R ^ (-((n : ℝ) + 2) / q) with hα
  set β : ℝ := R ^ ((n : ℝ) / (n + 1)) with hβ
  set Uq := eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal q) (volume.restrict Q) with hUq
  set Ff := eLpNorm f (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q) with hFf
  set E : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (U k - (interior Q).indicator u) (ENNReal.ofReal q) (volume.restrict O') with hE
  set E' : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (fun X => G k X - Lu X) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O') with hE'
  set S : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal C *
    (ENNReal.ofReal α * (Lc * (Uq + E k)) + ENNReal.ofReal β * (Ff + E' k)) with hS
  have hbound : ∀ k, K ≤ k → ∀ X ∈ Reg, ENNReal.ofReal (U k X) ≤ S k := by
    intro k hk X hX
    have hUc : ContDiff ℝ 2 (U k) := (mollify_classical hp1 hW k).1
    have hcls := hcl R t₁ x₀ (fun x t => U k (x, t)) (g k) (fun x t => c (x, t))
      (fun x t => a (x, t)) (fun x t => b (x, t)) hR hRR₀
      (fun z _ => hUc.contDiffAt) (fun z hz ξ => hell z (hQi ▸ hO'Q hz) ξ)
      (fun z hz => hbd z (hQi ▸ hO'Q hz)) (fun z _ => le_rfl) X.1 hX.1 X.2 hX.2
    have hI1 : (∫⁻ z in O', ENNReal.ofReal (max (U k (z.1, z.2)) 0 ^ q)) ^ ((1 : ℝ) / q) =
        eLpNorm (fun z => max (U k z) 0) (ENNReal.ofReal q) (volume.restrict O') :=
      lintegral_posPart_rpow_eq_eLpNorm hq0 hUc.continuous.aestronglyMeasurable
    have hI2 : (∫⁻ z in O', ENNReal.ofReal (max (g k z.1 z.2) 0 ^ (n + 1))) ^
        ((1 : ℝ) / (n + 1)) =
        eLpNorm (fun z => max (G k z) 0) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O') := by
      rw [← lintegral_posPart_pow_eq_eLpNorm n (hGm k)]
      congr 1
      refine setLIntegral_congr_fun hO'm fun z hz => ?_
      rw [hgG k hk z (hO'Cyl hz)]
    beta_reduce at hcls
    rw [hI1, hI2] at hcls
    -- the two norm bounds
    have hB1 : eLpNorm (fun z => max (U k z) 0) (ENNReal.ofReal q) (volume.restrict O') ≤
        Lc * (Uq + E k) := by
      have hm : AEStronglyMeasurable (fun z => max (U k z) 0) (volume.restrict O') :=
        ((continuous_id.max continuous_const).comp hUc.continuous).aestronglyMeasurable
      have hle : eLpNorm (fun z => max (U k z) 0) (ENNReal.ofReal q) (volume.restrict O') ≤
          eLpNorm ((fun z => max (u z) 0) + fun z => ‖(U k - (interior Q).indicator u) z‖)
            (ENNReal.ofReal q) (volume.restrict O') := by
        refine eLpNorm_mono_ae hm ((ae_restrict_mem hO'm).mono fun z hz => ?_)
        have hzi : z ∈ interior Q := hO'Q hz
        simp only [Pi.add_apply, Pi.sub_apply, indicator_of_mem hzi, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by positivity)]
        rcases le_total (U k z) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]
          have := le_abs_self (U k z - u z)
          linarith [le_max_left (u z) 0]
      refine hle.trans ((eLpNorm_add_le' _).trans ?_)
      gcongr
      · exact eLpNorm_mono_measure _ hres
      · exact eLpNorm_norm_le _ _
    have hB2 : eLpNorm (fun z => max (G k z) 0) (ENNReal.ofReal ((n : ℝ) + 1))
        (volume.restrict O') ≤ Ff + E' k := by
      have hle : eLpNorm (fun z => max (G k z) 0) (ENNReal.ofReal ((n : ℝ) + 1))
          (volume.restrict O') ≤
          eLpNorm ((fun z => ‖f z‖) + fun z => ‖G k z - Lu z‖) (ENNReal.ofReal ((n : ℝ) + 1))
            (volume.restrict O') := by
        refine eLpNorm_mono_ae ((continuous_id.max continuous_const).comp_aestronglyMeasurable
          (hGm k)) ?_
        have hineq' := ae_restrict_of_ae_restrict_of_subset (hO'Q.trans interior_subset) hineq
        filter_upwards [hineq'] with z hz
        simp only [Pi.add_apply, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by positivity)]
        have h1 := le_abs_self (G k z - Lu z)
        have h2 := le_abs_self (f z)
        have h3 : Lu z ≤ f z := hz
        rcases le_total (G k z) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]; linarith
      have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
      refine hle.trans ((eLpNorm_add_le hP1).trans ?_)
      gcongr
      · exact (eLpNorm_norm_le _ _).trans (eLpNorm_mono_measure _ hres)
      · exact eLpNorm_norm_le _ _
    refine hcls.trans ?_
    change _ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal α * (Lc * (Uq + E k)) + ENNReal.ofReal β * (Ff + E' k))
    gcongr
  -- the error terms tend to `0`
  have hEt : Tendsto E atTop (𝓝 0) := by
    have hfin : volume O' ≠ ⊤ :=
      (measure_mono hO'Cyl).trans_lt hCylc.measure_lt_top |>.ne
    set V : ℝ≥0∞ := volume O' ^ (1 / (ENNReal.ofReal q).toReal -
      1 / (ENNReal.ofReal ((n : ℝ) + 1)).toReal) with hV
    have hV : V ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ hfin
      rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal (by positivity), sub_nonneg]
      exact one_div_le_one_div_of_le hq0 hqle
    have hle : ∀ k, E k ≤ eLpNorm (U k - (interior Q).indicator u)
        (ENNReal.ofReal ((n : ℝ) + 1)) volume * V := by
      intro k
      have hmk : AEStronglyMeasurable (U k - (interior Q).indicator u) (volume.restrict O') :=
        ((hloc hu k).aestronglyMeasurable.sub
          ((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
            (hu.mono_measure (Measure.restrict_mono interior_subset le_rfl))).aestronglyMeasurable
            |>.restrict)
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqle) hmk).trans
        ?_
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    have h0 : Tendsto (fun k => eLpNorm (U k - (interior Q).indicator u)
        (ENNReal.ofReal ((n : ℝ) + 1)) volume * V) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const htu (Or.inr hV)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => zero_le)
      hle
  have hE't : Tendsto E' atTop (𝓝 0) := by
    refine tendsto_eLpNorm_operator_mollify hp1 hO'Q hO'm hW
      (fun i l => (ham i l).mono_measure hres) (fun i => (hbm i).mono_measure hres)
      (hcm.mono_measure hres) (Λ := Λ) fun X hX => ?_
    have h := hbd X (hQi ▸ hO'Q hX)
    exact ⟨h.1, fun i => (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (b X) i).trans h.2.1, h.2.2⟩
  have hSt : Tendsto S atTop (𝓝 (ENNReal.ofReal C *
      (ENNReal.ofReal α * (Lc * (Uq + 0)) + ENNReal.ofReal β * (Ff + 0)))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    refine Tendsto.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add hEt) (Or.inr hLc)) (Or.inr ENNReal.ofReal_ne_top))
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hE't) (Or.inr ENNReal.ofReal_ne_top))
  -- a.e. convergence of a subsequence
  have hmeas_conv : TendstoInMeasure volume U atTop ((interior Q).indicator u) :=
    tendstoInMeasure_of_tendsto_eLpNorm (ENNReal.ofReal_pos.mpr (by positivity)).ne' htu
  obtain ⟨ns, hns, hae⟩ := hmeas_conv.exists_seq_tendsto_ae
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hRegm] with X hXlim hXReg
  have hXi : X ∈ interior Q := hO'Q (hRegO' hXReg)
  rw [indicator_of_mem hXi] at hXlim
  have hfin : ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal α * (Lc * (Uq + 0)) + ENNReal.ofReal β * (Ff + 0)) := by
    refine le_of_tendsto_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hXlim)
      (hSt.comp hns.tendsto_atTop) ?_
    filter_upwards [hns.tendsto_atTop.eventually (eventually_ge_atTop K)] with i hi
    exact hbound (ns i) hi X hXReg
  refine hfin.trans ?_
  simp only [add_zero]
  have hL1 : Lc ≤ ENNReal.ofReal (Lc.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hLc]
    exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
  have hL2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Lc.toReal + 1) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [ENNReal.toReal_nonneg (a := Lc)])
  have hinner : ENNReal.ofReal α * (Lc * Uq) + ENNReal.ofReal β * Ff ≤
      ENNReal.ofReal (Lc.toReal + 1) * (ENNReal.ofReal α * Uq + ENNReal.ofReal β * Ff) := by
    rw [mul_add]
    refine add_le_add ?_ ?_
    · rw [mul_left_comm]
      exact mul_le_mul_left hL1 _
    · exact le_mul_of_one_le_left (zero_le) hL2
  calc ENNReal.ofReal C * (ENNReal.ofReal α * (Lc * Uq) + ENNReal.ofReal β * Ff)
      ≤ ENNReal.ofReal C * (ENNReal.ofReal (Lc.toReal + 1) *
          (ENNReal.ofReal α * Uq + ENNReal.ofReal β * Ff)) := mul_le_mul_right hinner _
    _ = _ := by rw [ENNReal.ofReal_mul hC.le, mul_assoc]

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
