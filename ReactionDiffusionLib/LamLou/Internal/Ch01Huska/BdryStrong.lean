/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryClassical
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.BdryMollify
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongLMP
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.MollifyClassical
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.OperatorConvergence

/-!
# The local maximum principle on `F × (t₁, t₁ + ρ²]` for strong subsolutions (internal)

`bdry_classical_lmp` passed to strong subsolutions `v ∈ W^{2,1}_{n+1}(Q)`, `f = 0`, as in
`Ch01KS.strong_lmp_cyl`: the mollifications `v_k` are classical subsolutions with right side
`g_k` (the operator applied to `v_k`), `g_k⁺ → 0` in `L^{n+1}`, `v_k → v` in `L^q` and uniformly
on `F × [t₁, t₁ + ρ²]`, and the spatial gradients converge uniformly
(`eventually_norm_fderiv_mollify_sub_le`), so the lateral exclusion condition, assumed for every
`C²` function whose gradient is uniformly close to that of `v`, holds for `v_k`, `k` large.
Outside `Q` the coefficients are replaced by `λ I`, `0`, `0` (only their values on `Q` enter).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.bdry_strong_lmp`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch01KS ReactionDiffusionLib.ParabolicEmbedding
  ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

theorem sum_smul_one_quad (lam : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ k, (lam • (1 : Matrix (Fin n) (Fin n) ℝ)) i k * ξ i * ξ k = lam * ‖ξ‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single i]
  · simp [Real.norm_eq_abs, sq]; ring
  · intro k _ hk; simp [Ne.symm hk]
  · simp

/-- **The local maximum principle on `F × (t₁, t₁ + ρ²]` for strong subsolutions.** -/
theorem bdry_strong_lmp (hn : 0 < n) {lam Λ R₀ L η₀ : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    (hL : 0 < L) (hη₀ : 0 < η₀) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ρ R' t₁ : ℝ) (c : EuclideanSpace ℝ (Fin n))
      (F : Set (EuclideanSpace ℝ (Fin n))) (Q : Set (EuclideanSpace ℝ (Fin n) × ℝ))
      (a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
      (cc v : EuclideanSpace ℝ (Fin n) × ℝ → ℝ)
      (Dv : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (x : EuclideanSpace ℝ (Fin n)) (t : ℝ),
      0 < ρ → ρ ≤ R₀ → ρ ≤ R' → R' ≤ L * ρ → IsCompact F → F ⊆ closedBall c ρ →
      IsOpen Q → F ×ˢ Icc t₁ (t₁ + ρ ^ 2) ⊆ Q →
      (∀ X ∈ Q, ∀ ξ : EuclideanSpace ℝ (Fin n), lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |cc X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q)) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q)) →
      AEStronglyMeasurable cc (volume.restrict Q) →
      LamLou.IsParabolicStrongSubsolution ((n : ℝ) + 1) Q a b cc (fun _ => 0) v →
      ContinuousOn v Q → ContinuousOn Dv Q →
      (∀ X ∈ Q, HasFDerivAt (fun y => v (y, X.2)) (Dv X) X.1) →
      x ∈ F → t ∈ Icc t₁ (t₁ + ρ ^ 2) →
      η₀ ≤ ((t - t₁) / ρ ^ 2 * (1 - ‖x - c‖ ^ 2 / ρ ^ 2) ^ 2) ^ (j + 1) →
      (∃ ε > 0, ∀ u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ, ContDiff ℝ 2 (uncurry u) →
        (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2), ‖fderiv ℝ (fun y => u y z.2) z.1 - Dv z‖ ≤ ε) →
        ∀ m : ℝ, η₀ * v (x, t) / 2 ≤ m → (∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2),
          cutoffV c ρ t₁ j u z.1 z.2 ≤ m) →
        ∀ y ∈ F, y ∉ interior F → ∀ τ ∈ Ioc t₁ (t₁ + ρ ^ 2),
        ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ < m / (8 * R') →
        m / 8 < cutoffV c ρ t₁ j u y τ →
        (∀ y' ∈ F, cutoffV c ρ t₁ j u y' τ ≤ cutoffV c ρ t₁ j u y τ + ⟪ξ, y' - y⟫) → False) →
      ENNReal.ofReal (v (x, t)) ≤ ENNReal.ofReal C *
        ENNReal.ofReal (ρ ^ (-((n : ℝ) + 2) / (((n : ℝ) + 1) / (j + 1)))) *
          eLpNorm (fun X => max (v X) 0) (ENNReal.ofReal (((n : ℝ) + 1) / (j + 1)))
            (volume.restrict (interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2))) := by
  obtain ⟨C, hC, hcl⟩ := bdry_classical_lmp (Λ := max Λ lam) hn hlam hR₀ hL hη₀ j
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  have hqle : q ≤ (n : ℝ) + 1 := by
    rw [hq, div_le_iff₀ (by positivity)]; nlinarith [(Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
  set Lc := ENNReal.LpAddConst (ENNReal.ofReal q) with hLcdef
  have hLc : Lc ≠ ⊤ := (ENNReal.LpAddConst_lt_top _).ne
  refine ⟨C * (Lc.toReal + 1), by positivity, ?_⟩
  intro ρ R' t₁ c F Q a b cc v Dv x t hρ hρR₀ hρR hRL hFc hF hQ hCylQ hell hbd ham hbm hcm hsub
    hvc hDvc hDv hxF ht hη hexcl
  rcases le_or_gt (v (x, t)) 0 with hvx | hvx
  · rw [ENNReal.ofReal_eq_zero.mpr hvx]; exact zero_le
  obtain ⟨ε, hε, hexcl⟩ := hexcl
  obtain ⟨vt, vx, vxx, hW, hineq⟩ := hsub
  have hp1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hQi : interior Q = Q := hQ.interior_eq
  set Cyl := F ×ˢ Icc t₁ (t₁ + ρ ^ 2) with hCyl
  set O := interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2) with hO
  have hOCyl : O ⊆ Cyl := prod_mono interior_subset Ioc_subset_Icc_self
  have hOQ : O ⊆ interior Q := by rw [hQi]; exact hOCyl.trans hCylQ
  have hOm : MeasurableSet O := isOpen_interior.measurableSet.prod measurableSet_Ioc
  have hCylc : IsCompact Cyl := hFc.prod isCompact_Icc
  have hxtC : (x, t) ∈ Cyl := ⟨hxF, ht⟩
  -- room for the mollifier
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
  obtain ⟨hu, hux, huxx, hut, -, -, -⟩ := isW21pSobolev_re hW
  obtain ⟨-, htu, -, -, -⟩ := strong_mollify hp1 hW
  classical
  -- modified coefficients
  set a' : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ := fun y s =>
    if (y, s) ∈ Q then a (y, s) else lam • (1 : Matrix (Fin n) (Fin n) ℝ) with ha'
  set b' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) := fun y s =>
    if (y, s) ∈ Q then b (y, s) else 0 with hb'
  set c' : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun y s =>
    if (y, s) ∈ Q then cc (y, s) else 0 with hc'
  have hell' : ∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a' z.1 z.2 i k * ξ i * ξ k := by
    intro z _ ξ
    by_cases hz : (z.1, z.2) ∈ Q
    · simp only [ha', hz, ↓reduceIte]; exact hell _ hz ξ
    · simp only [ha', hz, ↓reduceIte]; rw [sum_smul_one_quad]
  have hbd' : ∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2), (∀ i k, |a' z.1 z.2 i k| ≤ max Λ lam) ∧
      ‖b' z.1 z.2‖ ≤ max Λ lam ∧ |c' z.1 z.2| ≤ max Λ lam := by
    intro z _
    have hm : 0 ≤ max Λ lam := hlam.le.trans (le_max_right _ _)
    by_cases hz : (z.1, z.2) ∈ Q
    · simp only [ha', hb', hc', hz, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := hbd _ hz
      exact ⟨fun i k => (h1 i k).trans (le_max_left _ _), h2.trans (le_max_left _ _),
        h3.trans (le_max_left _ _)⟩
    · simp only [ha', hb', hc', hz, ↓reduceIte, norm_zero, abs_zero]
      refine ⟨fun i k => ?_, hm, hm⟩
      rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlam]
      refine (mul_le_of_le_one_right hlam.le ?_).trans (le_max_right _ _)
      by_cases hik : i = k
      · subst hik; simp
      · simp [hik]
  -- the mollifications
  set U : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun k =>
    mollify volume k ((interior Q).indicator v) with hUdef
  set G : ℕ → EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun k X =>
    mollify volume k ((interior Q).indicator vt) X -
      ∑ i, ∑ l, a X i l * mollify volume k ((interior Q).indicator (vxx i l)) X -
      ∑ i, b X i * mollify volume k ((interior Q).indicator (vx i)) X -
      cc X * mollify volume k ((interior Q).indicator v) X with hGdef
  set Lv : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun X =>
    vt X - ∑ i, ∑ l, a X i l * vxx i l X - ∑ i, b X i * vx i X - cc X * v X with hLv
  set g : ℕ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun k y s =>
    deriv (fun τ => U k (y, τ)) s -
      ∑ i, ∑ l, a' y s i l * fderiv ℝ (fderiv ℝ (fun y' => U k (y', s))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) -
      ∑ i, b' y s i * fderiv ℝ (fun y' => U k (y', s)) y (EuclideanSpace.single i 1) -
      c' y s * U k (y, s) with hgdef
  have hgG : ∀ k, K ≤ k → ∀ z ∈ Cyl, g k z.1 z.2 = G k z := by
    intro k hk z hz
    obtain ⟨-, hmc⟩ := mollify_classical hp1 hW k
    obtain ⟨h1, h2, h3⟩ := hmc z.1 z.2 (hgood k hk z hz)
    have hzQ : (z.1, z.2) ∈ Q := hCylQ hz
    simp only [hgdef, hGdef, hUdef, h1, h2, h3, ha', hb', hc', hzQ, ↓reduceIte]
  -- measurability on `O`
  have hres : volume.restrict O ≤ volume.restrict Q :=
    Measure.restrict_mono (hOQ.trans interior_subset) le_rfl
  have hloc {w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
      (hw : MemLp w (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q))
      (k : ℕ) : Continuous (mollify volume k ((interior Q).indicator w)) := by
    have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    exact continuous_mollify volume k
      (((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
        (hw.mono_measure (Measure.restrict_mono interior_subset le_rfl))).locallyIntegrable hp1')
  have hGm : ∀ k, AEStronglyMeasurable (G k) (volume.restrict O) := by
    intro k
    have ha2 := fun i l => (ham i l).mono_measure hres
    have hb2 := fun i => (hbm i).mono_measure hres
    have hc2 := hcm.mono_measure hres
    refine (((hloc hut k).aestronglyMeasurable.sub ?_).sub ?_).sub
      (hc2.mul (hloc hu k).aestronglyMeasurable)
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
        fun l _ => (ha2 i l).mul (hloc (huxx i l) k).aestronglyMeasurable
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hb2 i).mul (hloc (hux i) k).aestronglyMeasurable
  -- uniform convergence on the cylinder
  have hvm : AEStronglyMeasurable (Q.indicator v) volume :=
    (aestronglyMeasurable_indicator_iff hQ.measurableSet).2 hu.aestronglyMeasurable
  have hunif := eventually_abs_mollify_sub_le hQ hCylc hCylQ hvc hvm (half_pos hvx)
  have hgrad := eventually_norm_fderiv_mollify_sub_le hp1 hQ hCylc hCylQ hW hDv hDvc hε
  -- the classical estimate for `v_k`
  set α : ℝ := ρ ^ (-((n : ℝ) + 2) / q) with hα
  set β : ℝ := ρ ^ ((n : ℝ) / (n + 1)) with hβ
  set Uq := eLpNorm (fun X => max (v X) 0) (ENNReal.ofReal q) (volume.restrict O) with hUq
  set E : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (U k - (interior Q).indicator v) (ENNReal.ofReal q) (volume.restrict O) with hE
  set E' : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (fun X => G k X - Lv X) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O) with hE'
  set S : ℕ → ℝ≥0∞ := fun k => ENNReal.ofReal C *
    (ENNReal.ofReal α * (Lc * (Uq + E k)) + ENNReal.ofReal β * (0 + E' k)) with hS
  have hbound : ∀ᶠ k in atTop, ENNReal.ofReal (U k (x, t)) ≤ S k := by
    filter_upwards [eventually_ge_atTop K, hunif, hgrad] with k hk hku hkg
    have hUc : ContDiff ℝ 2 (U k) := (mollify_classical hp1 hW k).1
    have hUc' : ContDiff ℝ 2 (uncurry fun y s => U k (y, s)) := hUc
    have hUx : v (x, t) / 2 ≤ U k (x, t) := by
      have := hku (x, t) hxtC
      have e : U k (x, t) = mollify volume k (Q.indicator v) (x, t) := by
        simp only [hUdef, hQi]
      rw [← e] at this
      have h2 := neg_abs_le (U k (x, t) - v (x, t))
      linarith
    have hcls := hcl ρ R' t₁ c F (fun y s => U k (y, s)) (g k) c' a' b' x t hρ hρR₀ hρR hRL hFc hF
      hUc' hell' hbd' (fun z _ => le_rfl) hxF ht hη
      (fun m hm hmax y hy hyi τ hτ ξ hξ hv8 hcon => hexcl (fun y s => U k (y, s)) hUc'
        (fun z hz => hkg z hz) m (by
          have := mul_le_mul_of_nonneg_left hUx hη₀.le
          linarith) hmax y hy hyi τ hτ ξ hξ hv8 hcon)
    have hI1 : (∫⁻ z in O, ENNReal.ofReal (max (U k (z.1, z.2)) 0 ^ q)) ^ ((1 : ℝ) / q) =
        eLpNorm (fun z => max (U k z) 0) (ENNReal.ofReal q) (volume.restrict O) :=
      lintegral_posPart_rpow_eq_eLpNorm hq0 hUc.continuous.aestronglyMeasurable
    have hI2 : (∫⁻ z in O, ENNReal.ofReal (max (g k z.1 z.2) 0 ^ (n + 1))) ^
        ((1 : ℝ) / (n + 1)) =
        eLpNorm (fun z => max (G k z) 0) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O) := by
      rw [← lintegral_posPart_pow_eq_eLpNorm n (hGm k)]
      congr 1
      refine setLIntegral_congr_fun hOm fun z hz => ?_
      rw [hgG k hk z (hOCyl hz)]
    beta_reduce at hcls
    rw [hI1, hI2] at hcls
    have hB1 : eLpNorm (fun z => max (U k z) 0) (ENNReal.ofReal q) (volume.restrict O) ≤
        Lc * (Uq + E k) := by
      have hm : AEStronglyMeasurable (fun z => max (U k z) 0) (volume.restrict O) :=
        ((continuous_id.max continuous_const).comp hUc.continuous).aestronglyMeasurable
      have hle : eLpNorm (fun z => max (U k z) 0) (ENNReal.ofReal q) (volume.restrict O) ≤
          eLpNorm ((fun z => max (v z) 0) + fun z => ‖(U k - (interior Q).indicator v) z‖)
            (ENNReal.ofReal q) (volume.restrict O) := by
        refine eLpNorm_mono_ae hm ((ae_restrict_mem hOm).mono fun z hz => ?_)
        have hzi : z ∈ interior Q := hOQ hz
        simp only [Pi.add_apply, Pi.sub_apply, indicator_of_mem hzi, Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by positivity)]
        rcases le_total (U k z) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]
          have := le_abs_self (U k z - v z)
          linarith [le_max_left (v z) 0]
      refine hle.trans ((eLpNorm_add_le' _).trans ?_)
      gcongr
      exact eLpNorm_norm_le _ _
    have hB2 : eLpNorm (fun z => max (G k z) 0) (ENNReal.ofReal ((n : ℝ) + 1))
        (volume.restrict O) ≤ 0 + E' k := by
      have hle : eLpNorm (fun z => max (G k z) 0) (ENNReal.ofReal ((n : ℝ) + 1))
          (volume.restrict O) ≤
          eLpNorm (fun z => ‖G k z - Lv z‖) (ENNReal.ofReal ((n : ℝ) + 1))
            (volume.restrict O) := by
        refine eLpNorm_mono_ae ((continuous_id.max continuous_const).comp_aestronglyMeasurable
          (hGm k)) ?_
        have hineq' := ae_restrict_of_ae_restrict_of_subset (hOQ.trans interior_subset) hineq
        filter_upwards [hineq'] with z hz
        simp only [Real.norm_eq_abs]
        rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (abs_nonneg _)]
        have h1 := le_abs_self (G k z - Lv z)
        have h3 : Lv z ≤ 0 := hz
        rcases le_total (G k z) 0 with h | h
        · rw [max_eq_right h]; positivity
        · rw [max_eq_left h]; linarith
      rw [zero_add]
      exact hle.trans (eLpNorm_norm_le _ _)
    refine hcls.trans ?_
    change _ ≤ ENNReal.ofReal C *
      (ENNReal.ofReal α * (Lc * (Uq + E k)) + ENNReal.ofReal β * (0 + E' k))
    gcongr
  -- the error terms tend to `0`
  have hEt : Tendsto E atTop (𝓝 0) := by
    have hfin : volume O ≠ ⊤ :=
      (measure_mono hOCyl).trans_lt hCylc.measure_lt_top |>.ne
    set V : ℝ≥0∞ := volume O ^ (1 / (ENNReal.ofReal q).toReal -
      1 / (ENNReal.ofReal ((n : ℝ) + 1)).toReal) with hV
    have hV : V ≠ ⊤ := by
      refine ENNReal.rpow_ne_top_of_nonneg ?_ hfin
      rw [ENNReal.toReal_ofReal hq0.le, ENNReal.toReal_ofReal (by positivity), sub_nonneg]
      exact one_div_le_one_div_of_le hq0 hqle
    have hle : ∀ k, E k ≤ eLpNorm (U k - (interior Q).indicator v)
        (ENNReal.ofReal ((n : ℝ) + 1)) volume * V := by
      intro k
      have hmk : AEStronglyMeasurable (U k - (interior Q).indicator v) (volume.restrict O) :=
        ((hloc hu k).aestronglyMeasurable.sub
          ((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
            (hu.mono_measure (Measure.restrict_mono interior_subset le_rfl))).aestronglyMeasurable
            |>.restrict)
      refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqle) hmk).trans
        ?_
      rw [Measure.restrict_apply_univ]
      exact mul_le_mul_left (eLpNorm_mono_measure _ Measure.restrict_le_self) _
    have h0 : Tendsto (fun k => eLpNorm (U k - (interior Q).indicator v)
        (ENNReal.ofReal ((n : ℝ) + 1)) volume * V) atTop (𝓝 0) := by
      simpa using ENNReal.Tendsto.mul_const htu (Or.inr hV)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun k => zero_le)
      hle
  have hE't : Tendsto E' atTop (𝓝 0) := by
    refine tendsto_eLpNorm_operator_mollify hp1 hOQ hOm hW
      (fun i l => (ham i l).mono_measure hres) (fun i => (hbm i).mono_measure hres)
      (hcm.mono_measure hres) (Λ := Λ) fun X hX => ?_
    have h := hbd X (hQi ▸ hOQ hX)
    exact ⟨h.1, fun i => (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (b X) i).trans h.2.1, h.2.2⟩
  have hSt : Tendsto S atTop (𝓝 (ENNReal.ofReal C *
      (ENNReal.ofReal α * (Lc * (Uq + 0)) + ENNReal.ofReal β * (0 + 0)))) := by
    refine ENNReal.Tendsto.const_mul ?_ (Or.inr ENNReal.ofReal_ne_top)
    refine Tendsto.add (ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul
      (tendsto_const_nhds.add hEt) (Or.inr hLc)) (Or.inr ENNReal.ofReal_ne_top))
      (ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hE't) (Or.inr ENNReal.ofReal_ne_top))
  -- pointwise convergence at `(x, t)`
  have hpt : Tendsto (fun k => U k (x, t)) atTop (𝓝 (v (x, t))) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    obtain ⟨k₀, hk₀⟩ := eventually_atTop.1
      (eventually_abs_mollify_sub_le hQ hCylc hCylQ hvc hvm (half_pos hη))
    refine ⟨k₀, fun k hk => ?_⟩
    have := hk₀ k hk (x, t) hxtC
    have e : U k (x, t) = mollify volume k (Q.indicator v) (x, t) := by
      simp only [hUdef, hQi]
    rw [Real.dist_eq, e]
    linarith
  have hfin : ENNReal.ofReal (v (x, t)) ≤ ENNReal.ofReal C *
      (ENNReal.ofReal α * (Lc * (Uq + 0)) + ENNReal.ofReal β * (0 + 0)) :=
    le_of_tendsto_of_tendsto ((ENNReal.continuous_ofReal.tendsto _).comp hpt) hSt hbound
  refine hfin.trans ?_
  simp only [add_zero, mul_zero]
  have hL1 : Lc ≤ ENNReal.ofReal (Lc.toReal + 1) := by
    rw [← ENNReal.ofReal_toReal hLc]
    exact ENNReal.ofReal_le_ofReal (by rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]; linarith)
  calc ENNReal.ofReal C * (ENNReal.ofReal α * (Lc * Uq))
      ≤ ENNReal.ofReal C * (ENNReal.ofReal α * (ENNReal.ofReal (Lc.toReal + 1) * Uq)) := by
        gcongr
    _ = ENNReal.ofReal (C * (Lc.toReal + 1)) * ENNReal.ofReal α * Uq := by
        rw [ENNReal.ofReal_mul hC.le]; ring

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
