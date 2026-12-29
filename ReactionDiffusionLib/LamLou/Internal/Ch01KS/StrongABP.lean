/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongLMP
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The parabolic ABP maximum principle for strong subsolutions (internal)

The parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso estimate (`TauCeti.PDE.parabolic_abp_measure`,
vendored from PaperLib, for `C²` functions) passed to `w ∈ W^{2,1}_{n+1}(Q)` continuous on `Q`:
if `w_t − aⁱʲ D_{ij} w − bⁱ D_i w ≤ g` a.e. in the open set `Q ⊇ B̄_R(x₀) × [t₁, t₂]`, `w ≤ 0` on
the parabolic boundary of this cylinder and the drift is small, then
`w ≤ (C₀ Rⁿ)^{1/(n+1)} ‖g⁺‖_{L^{n+1}(B_R × (t₁, t₂])}` in the cylinder (Chen, Ch. 7, Theorem 1.5,
for the operator without zeroth-order term). This is the comparison tool for the barrier
arguments of the Krylov–Safonov theory (Chen, Ch. 7, Lemma 3.2), towards Lam–Lou, Theorem 1.2.5.

The mollifications `w_k` converge to `w` uniformly on the cylinder (`w` is uniformly continuous on
a compact neighbourhood), so `w_k − ε ≤ 0` on the parabolic boundary for large `k`; the operator
applied to `w_k` converges in `L^{n+1}` (`tendsto_eLpNorm_operator_mollify`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.strong_abp`

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Theorems 1.3–1.5, pp. 155–158.
* K. Tso, *On an Aleksandrov–Bakel'man type maximum principle for second-order parabolic
  equations*, Comm. Partial Differential Equations **10** (1985), 543–553.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti TauCeti.PDE Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal Topology RealInnerProductSpace

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- `⟪b, ∇f(x)⟫ = ∑ᵢ bᵢ Df(x) eᵢ`. -/
theorem inner_gradient_eq_sum (b : 𝔼) (f : 𝔼 → ℝ) (x : 𝔼) :
    ⟪b, gradient f x⟫ = ∑ i, b i * fderiv ℝ f x (EuclideanSpace.single i 1) := by
  rw [real_inner_comm, inner_gradient_left]
  have hb : ∑ i, b i • EuclideanSpace.single i (1 : ℝ) = b := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [← hb]
  simp [map_sum, map_smul, smul_eq_mul]

/-- The constant `C(n, λ)` of `TauCeti.PDE.parabolic_abp_measure`. -/
@[expose] def abpC (n : ℕ) (lam : ℝ) : ℝ :=
  (4 : ℝ) ^ (n + 1) * (2 : ℝ) ^ n /
    ((volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal * ((n + 1 : ℕ) : ℝ) ^ (n + 1) *
      lam ^ n)

theorem abpC_pos {lam : ℝ} (hlam : 0 < lam) : 0 < abpC n lam := by
  have hω : 0 < (volume (ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne
  unfold abpC
  positivity

/-- **Uniform convergence of the mollifications on a compact set** inside an open set where the
function is continuous. -/
theorem eventually_abs_mollify_sub_le {Q K : Set (𝔼 × ℝ)} (hQ : IsOpen Q) (hK : IsCompact K)
    (hKQ : K ⊆ Q) {w : 𝔼 × ℝ → ℝ} (hwc : ContinuousOn w Q)
    (hwm : AEStronglyMeasurable (Q.indicator w) volume) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ X ∈ K, |mollify volume k (Q.indicator w) X - w X| ≤ ε := by
  obtain ⟨δ, hδ, hthick⟩ := hK.exists_cthickening_subset_open hQ hKQ
  have hK' : IsCompact (cthickening δ K) := hK.cthickening
  obtain ⟨η, hη, hunif⟩ := Metric.uniformContinuousOn_iff_le.mp
    (hK'.uniformContinuousOn_of_continuous (hwc.mono hthick)) ε hε
  have hev : ∀ᶠ k : ℕ in atTop, (molBump (E := 𝔼 × ℝ) k).rOut < min δ η :=
    (tendsto_molBump_rOut.eventually (gt_mem_nhds (lt_min hδ hη)))
  filter_upwards [hev] with k hk X hX
  rw [mollify_eq]
  have hXK' : X ∈ cthickening δ K := self_subset_cthickening K hX
  have h := ContDiffBump.dist_normed_convolution_le (φ := molBump (E := 𝔼 × ℝ) k) (μ := volume)
    (x₀ := X) hwm (g := Q.indicator w) (ε := ε) (fun Y hY => by
      have hY' : Y ∈ cthickening δ K :=
        closedBall_subset_cthickening hX δ (ball_subset_closedBall
          (ball_subset_ball (hk.le.trans (min_le_left _ _)) hY))
      rw [indicator_of_mem (hthick hY'), indicator_of_mem (hthick hXK')]
      exact hunif Y hY' X hXK' ((mem_ball.mp hY).le.trans (hk.le.trans (min_le_right _ _))))
  rw [indicator_of_mem (hthick hXK'), Real.dist_eq] at h
  exact h

/-- **The parabolic ABP estimate for strong subsolutions.** Let `0 < n`, `Q` open with
`B̄_R(x₀) × [t₁, t₂] ⊆ Q`, `w ∈ W^{2,1}_{n+1}(Q)` continuous on `Q` with
`w_t − aⁱʲ D_{ij} w − bⁱ D_i w ≤ g` a.e. in `Q`, where `λ‖ξ‖² ≤ aξ·ξ`, `|aᵢₖ|, ‖b‖ ≤ Λ` on `Q`,
the coefficients are a.e. strongly measurable on `Q`, and the drift condition of
`TauCeti.PDE.parabolic_abp_measure` holds. If `w ≤ 0` at `t = t₁` and on `S_R(x₀) × [t₁, t₂]`,
then `w ≤ (C₀ Rⁿ)^{1/(n+1)} ‖g⁺‖_{L^{n+1}(B_R × (t₁, t₂])}` on `B_R(x₀) × (t₁, t₂]`. -/
theorem strong_abp (hn : 0 < n) {lam Λ R t₁ t₂ : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hR : 0 < R) (ht : t₁ < t₂)
    (hdrift : (2 : ℝ) ^ n / (((n + 1 : ℕ) : ℝ) ^ (n + 1) * lam ^ n) *
      Λ ^ (n + 1) * R ^ (n - 1) * (t₂ - t₁) ≤ 1)
    {x₀ : 𝔼} {Q : Set (𝔼 × ℝ)} (hQ : IsOpen Q) (hCylQ : closedBall x₀ R ×ˢ Icc t₁ t₂ ⊆ Q)
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {g w wt : 𝔼 × ℝ → ℝ}
    {wx : Fin n → 𝔼 × ℝ → ℝ} {wxx : Fin n → Fin n → 𝔼 × ℝ → ℝ}
    (hell : ∀ X ∈ Q, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k)
    (hbd : ∀ X ∈ Q, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ)
    (ham : ∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q))
    (hW : IsW21pSobolev ((n : ℝ) + 1) Q (fun X => (w X : ℂ)) (fun X => (wt X : ℂ))
      (fun i X => (wx i X : ℂ)) (fun i j X => (wxx i j X : ℂ)))
    (hineq : ∀ᵐ X ∂(volume.restrict Q),
      wt X - ∑ i, ∑ l, a X i l * wxx i l X - ∑ i, b X i * wx i X ≤ g X)
    (hwc : ContinuousOn w Q) (hbot : ∀ x ∈ closedBall x₀ R, w (x, t₁) ≤ 0)
    (hlat : ∀ x ∈ sphere x₀ R, ∀ t ∈ Icc t₁ t₂, w (x, t) ≤ 0) :
    ∀ X ∈ ball x₀ R ×ˢ Ioc t₁ t₂, ENNReal.ofReal (w X) ≤
      ENNReal.ofReal (abpC n lam * R ^ n) ^ ((1 : ℝ) / (n + 1)) *
        eLpNorm (fun Y => max (g Y) 0) (ENNReal.ofReal ((n : ℝ) + 1))
          (volume.restrict (ball x₀ R ×ˢ Ioc t₁ t₂)) := by
  intro X hX
  have hp1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hQi : interior Q = Q := hQ.interior_eq
  set Cyl := closedBall x₀ R ×ˢ Icc t₁ t₂ with hCyl
  set O := ball x₀ R ×ˢ Ioc t₁ t₂ with hO
  have hOCyl : O ⊆ Cyl := prod_mono ball_subset_closedBall Ioc_subset_Icc_self
  have hOQ : O ⊆ interior Q := by rw [hQi]; exact hOCyl.trans hCylQ
  have hOm : MeasurableSet O := measurableSet_ball.prod measurableSet_Ioc
  have hCylc : IsCompact Cyl := (isCompact_closedBall x₀ R).prod isCompact_Icc
  obtain ⟨δ, hδ, hthick⟩ := hCylc.exists_cthickening_subset_open hQ hCylQ
  set K : ℕ := ⌈2 / δ⌉₊ with hK
  have hgood : ∀ k, K ≤ k → ∀ Y ∈ Cyl, closedBall Y (2 / ((k : ℝ) + 1)) ⊆ interior Q := by
    intro k hk Y hY
    rw [hQi]
    refine (closedBall_subset_closedBall ?_).trans
      ((closedBall_subset_cthickening hY δ).trans hthick)
    rw [div_le_iff₀ (by positivity)]
    have h1 : 2 / δ ≤ k := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    rw [div_le_iff₀ hδ] at h1
    nlinarith
  obtain ⟨hw, hwx, hwxx, hwt, -, -, -⟩ := isW21pSobolev_re hW
  set W : ℕ → 𝔼 × ℝ → ℝ := fun k => mollify volume k ((interior Q).indicator w) with hWdef
  set G : ℕ → 𝔼 × ℝ → ℝ := fun k X =>
    mollify volume k ((interior Q).indicator wt) X -
      ∑ i, ∑ l, a X i l * mollify volume k ((interior Q).indicator (wxx i l)) X -
      ∑ i, b X i * mollify volume k ((interior Q).indicator (wx i)) X -
      (fun _ => (0 : ℝ)) X * mollify volume k ((interior Q).indicator w) X with hGdef
  set Lw : 𝔼 × ℝ → ℝ := fun X =>
    wt X - ∑ i, ∑ l, a X i l * wxx i l X - ∑ i, b X i * wx i X -
      (fun _ => (0 : ℝ)) X * w X with hLw
  have hres : volume.restrict O ≤ volume.restrict Q :=
    Measure.restrict_mono (hOQ.trans interior_subset) le_rfl
  have hloc {v : 𝔼 × ℝ → ℝ} (hv : MemLp v (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict Q))
      (k : ℕ) : Continuous (mollify volume k ((interior Q).indicator v)) := by
    have hp1' : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    exact continuous_mollify volume k
      (((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
        (hv.mono_measure (Measure.restrict_mono interior_subset le_rfl))).locallyIntegrable hp1')
  have hGm : ∀ k, AEStronglyMeasurable (G k) (volume.restrict O) := by
    intro k
    have ha' := fun i l => (ham i l).mono_measure hres
    have hb' := fun i => (hbm i).mono_measure hres
    refine (((hloc hwt k).aestronglyMeasurable.sub ?_).sub ?_).sub
      (aestronglyMeasurable_const.mul (hloc hw k).aestronglyMeasurable)
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _
        fun l _ => (ha' i l).mul (hloc (hwxx i l) k).aestronglyMeasurable
    · exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
        (hb' i).mul (hloc (hwx i) k).aestronglyMeasurable
  -- the operator converges
  set Gg := eLpNorm (fun Y => max (g Y) 0) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O)
    with hGg
  set E' : ℕ → ℝ≥0∞ := fun k =>
    eLpNorm (fun Y => G k Y - Lw Y) (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O) with hE'
  have hE't : Tendsto E' atTop (𝓝 0) := by
    refine tendsto_eLpNorm_operator_mollify hp1 hOQ hOm hW
      (fun i l => (ham i l).mono_measure hres) (fun i => (hbm i).mono_measure hres)
      aestronglyMeasurable_const (Λ := Λ) fun Y hY => ?_
    have h := hbd Y (hQi ▸ hOQ hY)
    exact ⟨h.1, fun i => (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (b Y) i).trans h.2,
      by simpa using hΛ⟩
  have hGle : ∀ k, eLpNorm (fun Y => max (G k Y) 0) (ENNReal.ofReal ((n : ℝ) + 1))
      (volume.restrict O) ≤ Gg + E' k := by
    intro k
    have hle : eLpNorm (fun Y => max (G k Y) 0) (ENNReal.ofReal ((n : ℝ) + 1))
        (volume.restrict O) ≤
        eLpNorm ((fun Y => max (g Y) 0) + fun Y => ‖G k Y - Lw Y‖)
          (ENNReal.ofReal ((n : ℝ) + 1)) (volume.restrict O) := by
      refine eLpNorm_mono_ae ((continuous_id.max continuous_const).comp_aestronglyMeasurable
        (hGm k)) ?_
      have hineq' := ae_restrict_of_ae_restrict_of_subset (hOQ.trans interior_subset) hineq
      filter_upwards [hineq'] with z hz
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (by positivity)]
      have h1 := le_abs_self (G k z - Lw z)
      have h3 : Lw z ≤ g z := by simpa [hLw] using hz
      rcases le_total (G k z) 0 with h | h
      · rw [max_eq_right h]; positivity
      · rw [max_eq_left h]; linarith [le_max_left (g z) 0]
    have hP1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp1
    refine hle.trans ((eLpNorm_add_le hP1).trans ?_)
    gcongr
    exact eLpNorm_norm_le _ _
  -- uniform convergence on the cylinder
  have hwm : AEStronglyMeasurable ((interior Q).indicator w) volume :=
    ((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
      (hw.mono_measure (Measure.restrict_mono interior_subset le_rfl))).aestronglyMeasurable
  set D := ENNReal.ofReal (abpC n lam * R ^ n) ^ ((1 : ℝ) / (n + 1)) with hD
  have hD' : D ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  -- the bound at level `ε`
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  have hε2 : (0 : ℝ) < ε / 2 := by positivity
  have hunif := eventually_abs_mollify_sub_le isOpen_interior hCylc
    (by rw [hQi]; exact hCylQ) (by rw [hQi]; exact hwc) hwm hε2
  have hbound : ∀ᶠ k in atTop, ENNReal.ofReal (w X - ε) ≤ D * (Gg + E' k) := by
    filter_upwards [hunif, eventually_ge_atTop K] with k hk hkK
    have hWc : ContDiff ℝ 2 (W k) := by
      have := (mollify_classical hp1 hW k).1
      exact this
    have hWX := hk X (hOCyl hX)
    rcases le_or_gt (W k X - ε / 2) 0 with hneg | hpos
    · have : w X - ε ≤ 0 := by
        have := (abs_le.mp hWX).1
        simp only [hWdef] at hneg
        linarith
      rw [ENNReal.ofReal_eq_zero.mpr this]; exact zero_le
    -- the ABP estimate for `v = W k − ε/2`
    set v : 𝔼 → ℝ → ℝ := fun x t => W k (x, t) - ε / 2 with hv
    have hvC : ∀ z ∈ Cyl, ContDiffAt ℝ 2 (Function.uncurry v) z := fun z _ =>
      (hWc.contDiffAt.sub contDiffAt_const : ContDiffAt ℝ 2 (fun z => W k z - ε / 2) z)
    have hvle : ∀ z ∈ Cyl, v z.1 z.2 ≤ w z + 0 := by
      intro z hz
      have := (abs_le.mp (hk z hz)).2
      simp only [hv, hWdef]
      linarith
    have hABP := parabolic_abp_measure (v := v) (a := fun x t => symmPart (a (x, t)))
      (b := fun x t => b (x, t)) (f := fun x t => G k (x, t)) (x₀ := x₀) (x_star := X.1)
      (t_star := X.2) (B := Λ) hn hR ht hlam hΛ hvC
      (fun x hx => by have := hvle (x, t₁) ⟨hx, le_rfl, ht.le⟩; linarith [hbot x hx])
      (fun x hx t htt => by
        have := hvle (x, t) ⟨sphere_subset_closedBall hx, htt⟩; linarith [hlat x hx t htt])
      hX.1 hX.2 (by simp only [hv]; exact hpos)
      (fun z _ => symmPart_isSymm _)
      (fun z hz ξ => by
        obtain ⟨h1, h2, -⟩ := mem_parabolicUpperContactSet.mp hz.1
        rw [sum_symmPart_quad]
        exact hell _ (hQi ▸ hOQ ⟨h1, h2⟩) ξ)
      (fun z hz => by
        obtain ⟨h1, h2, -⟩ := mem_parabolicUpperContactSet.mp hz.1
        exact (hbd _ (hQi ▸ hOQ ⟨h1, h2⟩)).2)
      (fun z hz => by
        obtain ⟨h1, h2, -⟩ := mem_parabolicUpperContactSet.mp hz.1
        have hzC : (z.1, z.2) ∈ Cyl := hOCyl ⟨h1, h2⟩
        obtain ⟨-, hmc⟩ := mollify_classical hp1 hW k
        obtain ⟨e1, e2, e3⟩ := hmc z.1 z.2 (hgood k hkK _ hzC)
        have hslice : ContDiffAt ℝ 2 (fun y => W k (y, z.2)) z.1 :=
          (hWc.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
        have hfd : fderiv ℝ (fun y => v y z.2) = fderiv ℝ (fun y => W k (y, z.2)) := by
          funext y; simp only [hv]; exact fderiv_sub_const _
        have hdt : deriv (v z.1) z.2 = deriv (fun τ => W k (z.1, τ)) z.2 := by
          simp only [hv]; exact deriv_sub_const _
        have hHs : (hessianMatrix (fun y => v y z.2) z.1).IsSymm := by
          have : ContDiffAt ℝ 2 (fun y => v y z.2) z.1 := hslice.sub contDiffAt_const
          exact hessianMatrix_isSymm this
        refine le_of_eq ?_
        rw [sum_symmPart_mul_of_isSymm _ _ hHs, inner_gradient_eq_sum, hdt]
        simp only [hessianMatrix_apply, hfd, e1, e2, e3, hGdef, hWdef, zero_mul, sub_zero])
      (by simpa using hdrift)
    -- from the contact set to `O`
    have hsub : parabolicUpperContactSet v x₀ R t₁ t₂ ∩ {z | 0 < v z.1 z.2} ⊆ O :=
      fun z hz => by
        obtain ⟨h1, h2, -⟩ := mem_parabolicUpperContactSet.mp hz.1
        exact ⟨h1, h2⟩
    have hint : ENNReal.ofReal ((W k X - ε / 2) ^ (n + 1)) ≤
        ENNReal.ofReal (abpC n lam * R ^ n) *
          ∫⁻ z in O, ENNReal.ofReal (max (G k z) 0 ^ (n + 1)) := by
      refine (le_of_eq_of_le ?_ hABP).trans ?_
      · simp only [hv]
      · simp only [abpC]
        gcongr
    have hroot := ENNReal.rpow_le_rpow hint (by positivity : (0 : ℝ) ≤ 1 / (n + 1))
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      lintegral_posPart_pow_eq_eLpNorm n (hGm k),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity), ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le] at hroot
    have hcancel : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by push_cast; field_simp
    rw [hcancel, Real.rpow_one] at hroot
    have hwW : w X - ε ≤ W k X - ε / 2 := by
      have := (abs_le.mp hWX).1
      simp only [hWdef]
      linarith
    calc ENNReal.ofReal (w X - ε) ≤ ENNReal.ofReal (W k X - ε / 2) :=
          ENNReal.ofReal_le_ofReal hwW
      _ ≤ D * eLpNorm (fun Y => max (G k Y) 0) (ENNReal.ofReal ((n : ℝ) + 1))
            (volume.restrict O) := hroot
      _ ≤ D * (Gg + E' k) := mul_le_mul_right (hGle k) _
  have hlim : Tendsto (fun k => D * (Gg + E' k)) atTop (𝓝 (D * (Gg + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add hE't) (Or.inr hD')
  have h1 : ENNReal.ofReal (w X - ε) ≤ D * Gg := by
    simpa using ge_of_tendsto hlim hbound
  calc ENNReal.ofReal (w X) = ENNReal.ofReal (w X - ε + ε) := by ring_nf
    _ ≤ ENNReal.ofReal (w X - ε) + ENNReal.ofReal ε := ENNReal.ofReal_add_le
    _ ≤ D * Gg + ENNReal.ofReal ε := add_le_add_left h1 _
    _ = D * Gg + ε := by rw [ENNReal.ofReal_coe_nnreal]

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
