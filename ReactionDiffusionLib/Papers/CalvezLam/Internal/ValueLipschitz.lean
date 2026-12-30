/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.TimeShift
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.XShift
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# The variational solution is locally Lipschitz on `[0, T) × ℝᵈ`

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (p. 5): "the variational solution `V(t, x)` [...]
is the unique locally Lipschitz viscosity solution of (1.1) over `[0, T) × ℝᵈ`". The Lipschitz
bound in `x` is `exists_toReal_variationalSolution_le_add_mul`. In time, for `0 ≤ s ≤ t < T` and
`|x| ≤ K`:

* `exists_toReal_variationalSolution_le_add_mul_sub`: `V(t, x) ≤ V(s, x) + C (t − s)` (stay at
  `x` during `[s, t]`);
* `exists_toReal_variationalSolution_ge_sub_mul_sub`: `V(s, x) ≤ V(t, x) + C (t − s)` (dynamic
  programming along a curve of nearly minimal action, the Lipschitz bound in `x`, and (L3));
* `locallyLipschitzOn_toReal_variationalSolution`: the real-valued function
  `(t, x) ↦ V(t, x)` is locally Lipschitz on `[0, T) × ℝᵈ`;
* `satisfiesG_toReal_variationalSolution`: under the constraint `min V(t, ·) = 0` at time `t`,
  the function `V(t, ·)` satisfies (G) (p. 12: "By Lemma 7, `x ↦ Vⱼ(t₀, x)` is coercive, and the
  other conditions in (G) are clearly satisfied").

No minimising curve is used.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology
open scoped NNReal

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T : ℝ}

/-- `V(t, x) ≤ V(s, x) + C (t − s)` for `0 ≤ s ≤ t < T`, `|x| ≤ K`. -/
theorem exists_toReal_variationalSolution_le_add_mul_sub
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) (hL3 : SatisfiesL3 L)
    (hg0 : ∀ x, 0 ≤ g x) (hI : BoundedVariationOn I (Ioo 0 T)) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T → ∀ x : 𝔼, ‖x‖ ≤ K →
      (variationalSolution L I g t x).toReal ≤
        (variationalSolution L I g s x).toReal + C * (t - s) := by
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hcomp : IsCompact (Icc (-J) J ×ˢ (Metric.closedBall (0 : 𝔼) K ×ˢ ({0} : Set 𝔼))) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod isCompact_singleton)
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hL.continuousOn
  refine ⟨|C|, abs_nonneg C, fun s t hs hst htT x hx ↦ ?_⟩
  have ht : t ∈ Ico 0 T := ⟨hs.trans hst, htT⟩
  have hfs := coe_toReal_variationalSolution hL hL3 hg0 hI ⟨hs, hst.trans_lt htT⟩ x
  have hft := coe_toReal_variationalSolution hL hL3 hg0 hI ht x
  have hint0 : IntervalIntegrable (fun r ↦ L (I r) x 0) volume 0 t :=
    intervalIntegrable_comp_of_bounded hL hI ht aestronglyMeasurable_const
      aestronglyMeasurable_const (K := ‖x‖) (R := 0) (fun _ _ ↦ le_rfl) (fun _ _ ↦ by simp)
  have hint : IntervalIntegrable (fun r ↦ L (I r) x 0) volume s t :=
    hint0.mono_set (uIcc_subset_uIcc (by rw [uIcc_of_le ht.1]; exact ⟨hs, hst⟩) right_mem_uIcc)
  have h := variationalSolution_le_add_integral (L := L) (I := I) (g := g) (η := fun _ ↦ x) hs hst
    ((LipschitzWith.const x).lipschitzOnWith.absolutelyContinuousOnInterval)
    (by simpa using hint) hfs.symm
  rw [← hft, EReal.coe_le_coe_iff] at h
  simp only [deriv_const'] at h
  have h2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t) (C := |C|)
    (f := fun r ↦ L (I r) x 0) (fun r hr ↦ by
      rw [uIoc_of_le hst] at hr
      have hr' : r ∈ Ioo 0 T := ⟨hs.trans_lt hr.1, hr.2.trans_lt htT⟩
      exact (hC (I r, x, 0) ⟨⟨(hIJ r hr').1.le, (hIJ r hr').2.le⟩, by simpa using hx,
        rfl⟩).trans (le_abs_self C))
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hst)] at h2
  linarith [le_abs_self (∫ r in s..t, L (I r) x 0)]

/-- `V(s, x) ≤ V(t, x) + C (t − s)` for `0 ≤ s ≤ t < T`, `|x| ≤ K`. -/
theorem exists_toReal_variationalSolution_ge_sub_mul_sub
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) (K : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t : ℝ, 0 ≤ s → s ≤ t → t < T → ∀ x : 𝔼, ‖x‖ ≤ K →
      (variationalSolution L I g s x).toReal ≤
        (variationalSolution L I g t x).toReal + C * (t - s) := by
  obtain ⟨J, hJ, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  obtain ⟨CΘ, hCΘ, Θ, hΘ, hΘs, hLb⟩ := hL3 J hJ
  obtain ⟨C₀, hC₀, hup⟩ := variationalSolution_le_add_mul hL hI K
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn
    hgL.continuous.continuousOn
  set M : ℝ := |G| + C₀ * |T| + 1 with hM
  obtain ⟨K', hK'⟩ := exists_bound_of_action_le hL3 hI hg0 K M
  obtain ⟨Λ, hΛ, hlip⟩ := exists_toReal_variationalSolution_le_add_mul hL hLx hL3 hL4 hgL hg0 hI
    (max |K| |K'|)
  obtain ⟨Cs, hCs, hsup⟩ := exists_mul_sub_le_of_superlinear hΘ hΘs Λ
  refine ⟨Cs + CΘ, by positivity, fun s t hs hst htT x hx ↦ ?_⟩
  have ht : t ∈ Ico 0 T := ⟨hs.trans hst, htT⟩
  have hsT : s ∈ Ico 0 T := ⟨hs, hst.trans_lt htT⟩
  have hft := coe_toReal_variationalSolution hL hL3 hg0 hI ht x
  set vt := (variationalSolution L I g t x).toReal with hvt
  set vs := (variationalSolution L I g s x).toReal with hvs
  by_contra hcon
  rw [not_le] at hcon
  set ε : ℝ := min 1 (vs - (vt + (Cs + CΘ) * (t - s))) with hε
  have hεpos : 0 < ε := lt_min one_pos (sub_pos.mpr hcon)
  obtain ⟨γ, hγ, hγx, hint, hlt⟩ := exists_action_lt (L := L) (I := I) (g := g) (t := t) (x := x)
    (c := vt + ε) (by rw [← hft, EReal.coe_lt_coe_iff]; linarith)
  have htT' : t ≤ |T| := htT.le.trans (le_abs_self T)
  have hvtM : vt + ε ≤ M := by
    have h1 := hup g t ht x hx
    rw [← hft, EReal.coe_le_coe_iff] at h1
    have h2 : g x ≤ |G| := by
      have := hG x (by simpa using hx)
      rw [Real.norm_eq_abs] at this
      exact (le_abs_self _).trans (this.trans (le_abs_self G))
    have h3 : C₀ * t ≤ C₀ * |T| := mul_le_mul_of_nonneg_left htT' hC₀
    linarith [min_le_left 1 (vs - (vt + (Cs + CΘ) * (t - s)))]
  obtain ⟨-, hsupγ⟩ := hK' t ht γ hγ hint (by rw [hγx]; exact hx) (by linarith)
  have hmem : s ∈ uIcc 0 t := by rw [uIcc_of_le ht.1]; exact ⟨hs, hst⟩
  -- dynamic programming along `γ`
  have hfγ := coe_toReal_variationalSolution hL hL3 hg0 hI hsT (γ s)
  have h1 := add_le_action_of_eq (L := L) (I := I) (g := g) hs hst hγ hint hfγ.symm
  -- the Lipschitz bound in `x`
  have h2 := hlip s hsT (γ s) x ((hsupγ s ⟨hs, hst⟩).trans
    ((le_abs_self K').trans (le_max_right _ _))) (hx.trans ((le_abs_self K).trans
      (le_max_left _ _)))
  have h3 := norm_sub_le_integral_norm_deriv_of_le hst
    (hγ.mono (uIcc_subset_uIcc hmem right_mem_uIcc))
  rw [hγx] at h3
  -- (L3) on `[s, t]`
  have hd : IntervalIntegrable (fun r ↦ ‖deriv γ r‖) volume s t :=
    (hγ.intervalIntegrable_deriv_of_finiteDimensional.norm).mono_set
      (uIcc_subset_uIcc hmem right_mem_uIcc)
  have hint' : IntervalIntegrable (fun r ↦ L (I r) (γ r) (deriv γ r)) volume s t :=
    hint.mono_set (uIcc_subset_uIcc hmem right_mem_uIcc)
  have h4 : ∫ r in s..t, (Λ * ‖deriv γ r‖ - (Cs + CΘ)) ≤
      ∫ r in s..t, L (I r) (γ r) (deriv γ r) :=
    intervalIntegral.integral_mono_on_of_le_Ioo hst ((hd.const_mul Λ).sub intervalIntegrable_const)
      hint' fun r hr ↦ by
        have h5 := hLb (I r) (hIJ r ⟨hs.trans_lt hr.1, hr.2.trans htT⟩) (γ r) (deriv γ r)
        have h6 := hsup ‖deriv γ r‖ (norm_nonneg _)
        linarith
  rw [intervalIntegral.integral_sub (hd.const_mul Λ) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at h4
  have h7 : Λ * ‖x - γ s‖ ≤ Λ * ∫ r in s..t, ‖deriv γ r‖ := mul_le_mul_of_nonneg_left h3 hΛ
  have h8 : ε ≤ vs - (vt + (Cs + CΘ) * (t - s)) := min_le_right _ _
  linarith

/-- **`V` is locally Lipschitz on `[0, T) × ℝᵈ`** (as a real-valued function). -/
theorem locallyLipschitzOn_toReal_variationalSolution
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) :
    LocallyLipschitzOn (Ico 0 T ×ˢ univ)
      (fun z : ℝ × 𝔼 ↦ (variationalSolution L I g z.1 z.2).toReal) := by
  intro z _
  set K : ℝ := ‖z.2‖ + 1 with hK
  obtain ⟨Λ, hΛ, hlip⟩ := exists_toReal_variationalSolution_le_add_mul hL hLx hL3 hL4 hgL hg0 hI K
  obtain ⟨C₁, hC₁, hup⟩ := exists_toReal_variationalSolution_le_add_mul_sub (g := g) hL hL3 hg0
    hI K
  obtain ⟨C₂, hC₂, hlow⟩ := exists_toReal_variationalSolution_ge_sub_mul_sub hL hLx hL3 hL4 hgL
    hg0 hI K
  have htime : ∀ s t : ℝ, s ∈ Ico 0 T → t ∈ Ico 0 T → ∀ x : 𝔼, ‖x‖ ≤ K →
      |(variationalSolution L I g t x).toReal - (variationalSolution L I g s x).toReal| ≤
        (C₁ + C₂) * |t - s| := by
    have key : ∀ s t : ℝ, s ∈ Ico 0 T → t ∈ Ico 0 T → s ≤ t → ∀ x : 𝔼, ‖x‖ ≤ K →
        |(variationalSolution L I g t x).toReal - (variationalSolution L I g s x).toReal| ≤
          (C₁ + C₂) * |t - s| := fun s t hs ht hst x hx ↦ by
      have h1 := hup s t hs.1 hst ht.2 x hx
      have h2 := hlow s t hs.1 hst ht.2 x hx
      have h3 : 0 ≤ t - s := sub_nonneg.mpr hst
      rw [abs_of_nonneg h3, abs_le]
      constructor <;> nlinarith
    intro s t hs ht x hx
    rcases le_total s t with hst | hts
    · exact key s t hs ht hst x hx
    · rw [abs_sub_comm, abs_sub_comm t s]
      exact key t s ht hs hts x hx
  refine ⟨(Λ + (C₁ + C₂)).toNNReal, Ico 0 T ×ˢ Metric.closedBall (0 : 𝔼) K, ?_, ?_⟩
  · refine mem_nhdsWithin.mpr ⟨univ ×ˢ Metric.ball z.2 1, isOpen_univ.prod Metric.isOpen_ball,
      ⟨mem_univ _, Metric.mem_ball_self one_pos⟩, fun w hw ↦ ⟨hw.2.1, ?_⟩⟩
    have h1 : dist w.2 z.2 < 1 := hw.1.2
    rw [mem_closedBall_zero_iff, hK]
    rw [dist_eq_norm] at h1
    linarith [norm_le_insert' w.2 z.2]
  · refine LipschitzOnWith.of_dist_le_mul fun w hw w' hw' ↦ ?_
    have hw2 : ‖w.2‖ ≤ K := by simpa using hw.2
    have hw2' : ‖w'.2‖ ≤ K := by simpa using hw'.2
    have h1 := hlip w.1 hw.1 w'.2 w.2 hw2' hw2
    have h2 := hlip w.1 hw.1 w.2 w'.2 hw2 hw2'
    have h3 := htime w'.1 w.1 hw'.1 hw.1 w'.2 hw2'
    rw [norm_sub_rev] at h2
    have h4 : ‖w.2 - w'.2‖ ≤ dist w w' := by
      rw [← dist_eq_norm]
      exact le_max_right _ _
    have h5 : |w.1 - w'.1| ≤ dist w w' := by
      rw [← Real.dist_eq]
      exact le_max_left _ _
    have h6 : 0 ≤ C₁ + C₂ := by positivity
    rw [Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
    have h7 := abs_le.mp h3
    rw [abs_le]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_left h4 hΛ,
      mul_le_mul_of_nonneg_left h5 h6]

/-- `V(t, ·)` is locally Lipschitz, for `t ∈ [0, T)`. -/
theorem locallyLipschitz_toReal_variationalSolution
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hgL : LocallyLipschitz g) (hg0 : ∀ x, 0 ≤ g x)
    (hI : BoundedVariationOn I (Ioo 0 T)) {t : ℝ} (ht : t ∈ Ico 0 T) :
    LocallyLipschitz (fun x : 𝔼 ↦ (variationalSolution L I g t x).toReal) := by
  intro x
  obtain ⟨Λ, hΛ, hlip⟩ := exists_toReal_variationalSolution_le_add_mul hL hLx hL3 hL4 hgL hg0 hI
    (‖x‖ + 1)
  refine ⟨Λ.toNNReal, Metric.ball x 1, Metric.ball_mem_nhds x one_pos,
    LipschitzOnWith.of_dist_le_mul fun y hy y' hy' ↦ ?_⟩
  have hn : ∀ w ∈ Metric.ball x 1, ‖w‖ ≤ ‖x‖ + 1 := fun w hw ↦ by
    have h1 : dist w x < 1 := hw
    rw [dist_eq_norm] at h1
    linarith [norm_le_insert' w x]
  have h1 := hlip t ht y' y (hn y' hy') (hn y hy)
  have h2 := hlip t ht y y' (hn y hy) (hn y' hy')
  rw [norm_sub_rev] at h2
  rw [Real.dist_eq, Real.coe_toNNReal _ hΛ, dist_eq_norm, abs_le]
  constructor <;> linarith

/-- Under the constraint `min V(t, ·) = 0` at time `t ∈ [0, T)`, the function `V(t, ·)` satisfies
(G). -/
theorem satisfiesG_toReal_variationalSolution
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    (hLx : ∀ i v, Differentiable ℝ (fun y ↦ L i y v)) (hL3 : SatisfiesL3 L)
    (hL4 : SatisfiesL4 L) (hg : SatisfiesG g) (hI : BoundedVariationOn I (Ioo 0 T)) {t : ℝ}
    (ht : t ∈ Ico 0 T)
    (hmin : (∀ x, 0 ≤ variationalSolution L I g t x) ∧ ∃ x, variationalSolution L I g t x = 0) :
    SatisfiesG (fun x : 𝔼 ↦ (variationalSolution L I g t x).toReal) := by
  refine ⟨locallyLipschitz_toReal_variationalSolution hL hLx hL3 hL4 hg.1 hg.2.1 hI ht,
    fun x ↦ EReal.toReal_nonneg (hmin.1 x), ?_, ?_⟩
  · obtain ⟨x, hx⟩ := hmin.2
    exact ⟨x, by simp [hx]⟩
  · refine tendsto_atTop.mpr fun M ↦ ?_
    obtain ⟨K, hK⟩ := exists_norm_le_of_variationalSolution_le hL3 hg hI M
    filter_upwards [(isCompact_closedBall (0 : 𝔼) K).compl_mem_cocompact] with x hx
    by_contra hcon
    rw [not_le] at hcon
    refine hx ?_
    rw [mem_closedBall_zero_iff]
    refine hK t ht x ?_
    rw [← coe_toReal_variationalSolution hL hL3 hg.2.1 hI ht x, EReal.coe_le_coe_iff]
    exact hcon.le

end CalvezLam.Internal
