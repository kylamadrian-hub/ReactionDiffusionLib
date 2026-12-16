/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Higher
public import TauCeti.Analysis.FunctionalSpaces.SobolevInequality
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# A Sobolev bound in `x` on the time slices

Infrastructure for Krylov, GSM 96, Lemma 4.2.5 (p. 102). For a smooth `h(t, x)` and `|x| < 1`,

`|h(s, x)| ≤ N Σ_{l ≤ d} Σ_{|ι| = l} ∫_{B_{R'}} |D^ι h(s, y)| dy`  (`slice_embedding`),

with `N = N(d, R')`, `R' > 1`. Proof: the critical Sobolev inequality `|H(x)| ≤ ∫ ‖D^d H‖` for
compactly supported `H` (TauCeti, `HasCompactSupport.eNorm_le_lmarginal_iteratedFDeriv`), applied
to `H = ζ h(s, ·)` with a cut-off `ζ`, and the Leibniz rule.

* `iteratedFDeriv_slice_apply`: the `k`-th derivative of `y ↦ h(s, y)` on the coordinate vectors is
  `D^ι h(s, y)`.
* `norm_multilinear_le_sum`: the operator norm of a multilinear map on `(ℝ^d, |·|_∞)` is at most
  the sum of its values on the coordinate vectors.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

theorem fderiv_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : ℝ × (Fin d → ℝ) → F} (hG : Differentiable ℝ G) (s : ℝ) (y e : Fin d → ℝ) :
    fderiv ℝ (fun y => G (s, y)) y e = dd ((0 : ℝ), e) G (s, y) := by
  have h1 : HasFDerivAt (fun y : Fin d → ℝ => ((s, y) : ℝ × (Fin d → ℝ)))
      ((0 : (Fin d → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (Fin d → ℝ))) y :=
    (hasFDerivAt_const s y).prodMk (hasFDerivAt_id y)
  change fderiv ℝ (G ∘ fun y => ((s, y) : ℝ × (Fin d → ℝ))) y e = _
  rw [((hG (s, y)).hasFDerivAt.comp y h1).fderiv]
  simp [dd]

/-- The derivatives of a time slice along the coordinate vectors. -/
theorem iteratedFDeriv_slice_apply {h : ℝ × (Fin d → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ) :
    ∀ {k : ℕ} (ι : Fin k → Fin d) (y : Fin d → ℝ),
      iteratedFDeriv ℝ k (fun y => h (s, y)) y (fun i => Pi.single (ι i) 1) = dxs ι h (s, y)
  | 0, ι, y => by rw [iteratedFDeriv_zero_apply]; rfl
  | k + 1, ι, y => by
    have hF : ContDiff ℝ ∞ fun y : Fin d → ℝ => h (s, y) := hh.comp (by fun_prop)
    rw [iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply
      ((hF.differentiable_iteratedFDeriv (by exact_mod_cast ENat.natCast_lt_top k)) y)]
    have hfun : (fun y' => iteratedFDeriv ℝ k (fun y => h (s, y)) y'
        (Fin.tail fun i => (Pi.single (ι i) 1 : Fin d → ℝ))) =
        fun y' => dxs (Fin.tail ι) h (s, y') := by
      funext y'
      exact iteratedFDeriv_slice_apply hh s (Fin.tail ι) y'
    rw [hfun, fderiv_slice (differentiable_of_smooth (contDiff_dxs hh _))]
    rfl

/-- The norm of a multilinear map on `(ℝ^d, |·|_∞)` is at most the sum of its values on the
coordinate vectors. -/
theorem norm_multilinear_le_sum {k : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin k => Fin d → ℝ) ℝ) :
    ‖M‖ ≤ ∑ ι : Fin k → Fin d, |M (fun i => Pi.single (ι i) 1)| := by
  refine M.opNorm_le_bound (Finset.sum_nonneg fun _ _ => abs_nonneg _) fun m => ?_
  have hm : m = fun i => ∑ j, m i j • (Pi.single j 1 : Fin d → ℝ) := by
    funext i; ext l; simp [Pi.single_apply]
  set e : Fin k → (Fin d → Fin d → ℝ) := fun _ j => Pi.single j 1
  calc |M m| = |M (fun i => ∑ j, m i j • e i j)| := by rw [← hm]
    _ = |∑ r : Fin k → Fin d, (∏ i, m i (r i)) * M (fun i => Pi.single (r i) 1)| := by
        rw [M.map_sum]; simp_rw [M.map_smul_univ, smul_eq_mul]; rfl
    _ ≤ ∑ r : Fin k → Fin d, |∏ i, m i (r i)| * |M (fun i => Pi.single (r i) 1)| := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
        simp only [abs_mul]
    _ ≤ ∑ r : Fin k → Fin d, (∏ i, ‖m i‖) * |M (fun i => Pi.single (r i) 1)| := by
        refine Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [Finset.abs_prod]
        refine Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        have := norm_le_pi_norm (m i) (r i)
        rwa [Real.norm_eq_abs] at this
    _ = (∑ r : Fin k → Fin d, |M (fun i => Pi.single (r i) 1)|) * ∏ i, ‖m i‖ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => ?_; ring

theorem norm_iteratedFDeriv_slice_le {h : ℝ × (Fin d → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (s : ℝ)
    (k : ℕ) (y : Fin d → ℝ) :
    ‖iteratedFDeriv ℝ k (fun y => h (s, y)) y‖ ≤ ∑ ι : Fin k → Fin d, |dxs ι h (s, y)| := by
  refine (norm_multilinear_le_sum _).trans (le_of_eq ?_)
  simp only [iteratedFDeriv_slice_apply hh]

theorem integrableOn_eBall_of_continuous {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (R : ℝ) :
    IntegrableOn g (eBall d R) := by
  refine (hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Fin d → ℝ) R)).mono_set
    (eBall_subset_closedBall R)

/-- **Sobolev bound in `x`.** -/
theorem slice_embedding {R' : ℝ} (hR' : 1 < R') :
    ∃ N, 0 ≤ N ∧ ∀ h : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ h → ∀ (s : ℝ), ∀ x ∈ eBall d 1,
      |h (s, x)| ≤ N * ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d,
        ∫ y in eBall d R', |dxs ι h (s, y)| := by
  set R'' := (1 + R') / 2
  have h1R'' : (1 : ℝ) ^ 2 < R'' ^ 2 := by
    apply pow_lt_pow_left₀ (by simp only [R'']; linarith) zero_le_one (by norm_num)
  have hR''R' : R'' ^ 2 < R' ^ 2 :=
    pow_lt_pow_left₀ (by simp only [R'']; linarith) (by simp only [R'']; linarith) (by norm_num)
  have hR''0 : 0 ≤ R'' := by simp only [R'']; linarith
  set ζ : (Fin d → ℝ) → ℝ := radCut 1 R''
  have hζs : ContDiff ℝ ∞ ζ := contDiff_radCut 1 R''
  have hζc : HasCompactSupport ζ := hasCompactSupport_radCut h1R'' hR''0
  -- bounds of the derivatives of `ζ`
  have hb : ∀ l, ∃ C, ∀ y, ‖iteratedFDeriv ℝ l ζ y‖ ≤ C := fun l =>
    (hζs.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hζc.iteratedFDeriv l)
  choose Cf hCf using hb
  set Cζ := ∑ l ∈ Finset.range (d + 1), |Cf l|
  have hCζ : ∀ l ∈ Finset.range (d + 1), ∀ y, ‖iteratedFDeriv ℝ l ζ y‖ ≤ Cζ := by
    intro l hl y
    exact (hCf l y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun l => |Cf l|) (fun _ _ => abs_nonneg _) hl))
  set B := ∑ l ∈ Finset.range (d + 1), (d.choose l : ℝ)
  refine ⟨B * Cζ, by positivity, fun h hh s x hx => ?_⟩
  set F : (Fin d → ℝ) → ℝ := fun y => h (s, y)
  have hF : ContDiff ℝ ∞ F := hh.comp (by fun_prop)
  set H : (Fin d → ℝ) → ℝ := fun y => ζ y * F y
  have hHs : ContDiff ℝ ∞ H := hζs.mul hF
  have hHc : HasCompactSupport H := hζc.mul_right
  -- outside `B_{R'}`, `H` and its derivatives vanish
  have hout : ∀ y, y ∉ eBall d R' → iteratedFDeriv ℝ d H y = 0 := by
    intro y hy
    have hy' : R'' ^ 2 < ∑ i, y i ^ 2 := by
      rw [mem_eBall_iff (by linarith)] at hy; linarith [not_lt.1 hy]
    have hts : y ∉ tsupport H := by
      have hsub : tsupport H ⊆ {y | ∑ i, y i ^ 2 ≤ R'' ^ 2} := by
        refine closure_minimal (fun y hy => ?_) (isClosed_le (by fun_prop) continuous_const)
        by_contra hc
        exact hy (by simp [H, ζ, radCut_eq_zero h1R'' (not_le.1 hc).le])
      exact fun h => absurd (hsub h) (not_le.2 hy')
    exact image_eq_zero_of_notMem_tsupport (fun h => hts (tsupport_iteratedFDeriv_subset d h))
  -- the critical Sobolev inequality
  have hint : Integrable (fun y => ‖iteratedFDeriv ℝ d H y‖) := by
    exact ((hHs.continuous_iteratedFDeriv (by simp)).norm
      ).integrable_of_hasCompactSupport (hHc.iteratedFDeriv d).norm
  have hsob : |H x| ≤ ∫ y, ‖iteratedFDeriv ℝ d H y‖ := by
    have h0 := hHc.eNorm_le_lmarginal_iteratedFDeriv (ContinuousLinearEquiv.refl ℝ (Fin d → ℝ))
      (fun i => by
        rw [ContinuousLinearEquiv.coe_refl', id_eq, Pi.norm_single, norm_one]) Finset.univ
      (by simpa using hHs.of_le (by simp)) x
    rw [lmarginal_univ, Finset.card_univ, Fintype.card_fin] at h0
    simp only [ContinuousLinearEquiv.coe_refl', id_eq] at h0
    rw [← volume_pi, ← ofReal_integral_norm_eq_lintegral_eNorm
      ((hHs.continuous_iteratedFDeriv (by simp)).integrable_of_hasCompactSupport
        (hHc.iteratedFDeriv d)), ← ofReal_norm] at h0
    rw [← Real.norm_eq_abs]
    exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).1
      (by simpa using h0)
  have hHx : H x = h (s, x) := by
    have : ζ x = 1 := radCut_eq_one h1R'' (by rw [mem_eBall_iff zero_le_one] at hx; exact hx.le)
    simp [H, F, this]
  rw [← hHx]
  refine hsob.trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := eBall d R') (fun y hy => by
    simp [hout y hy])]
  -- the Leibniz rule
  have hdx : ∀ l ι, Continuous fun y => |dxs (n := l) ι h (s, y)| := fun l ι =>
    ((contDiff_dxs hh ι).continuous.comp (by fun_prop)).abs
  have hle : ∀ y, ‖iteratedFDeriv ℝ d H y‖ ≤ ∑ l ∈ Finset.range (d + 1), (d.choose l : ℝ) *
      Cζ * ∑ l' ∈ Finset.range (d + 1), ∑ ι : Fin l' → Fin d, |dxs ι h (s, y)| := by
    intro y
    refine (norm_iteratedFDeriv_mul_le hζs hF y (by simp)).trans
      (Finset.sum_le_sum fun l hl => ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_left (hCζ l hl y) (by positivity)) ?_
      (norm_nonneg _) (by positivity)
    refine (norm_iteratedFDeriv_slice_le hh s (d - l) y).trans ?_
    exact Finset.single_le_sum (f := fun l' => ∑ ι : Fin l' → Fin d, |dxs ι h (s, y)|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_range.2 (by omega))
  have hrhs : Continuous fun y => ∑ l' ∈ Finset.range (d + 1), ∑ ι : Fin l' → Fin d,
      |dxs ι h (s, y)| :=
    continuous_finsetSum _ fun l' _ => continuous_finsetSum _ fun ι _ => hdx l' ι
  calc ∫ y in eBall d R', ‖iteratedFDeriv ℝ d H y‖
      ≤ ∫ y in eBall d R', B * Cζ * ∑ l' ∈ Finset.range (d + 1), ∑ ι : Fin l' → Fin d,
          |dxs ι h (s, y)| := by
        refine setIntegral_mono_on (hint.integrableOn)
          ((integrableOn_eBall_of_continuous hrhs R').const_mul _) (isOpen_eBall R').measurableSet
          fun y _ => (hle y).trans (le_of_eq ?_)
        simp only [B, Finset.sum_mul]
    _ = B * Cζ * ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d,
          ∫ y in eBall d R', |dxs ι h (s, y)| := by
        rw [integral_const_mul, integral_finsetSum _ fun l' _ => integrable_finsetSum _
          fun ι _ => integrableOn_eBall_of_continuous (hdx l' ι) R']
        congr 1
        refine Finset.sum_congr rfl fun l' _ => ?_
        exact integral_finsetSum _ fun ι _ => integrableOn_eBall_of_continuous (hdx l' ι) R'

end ReactionDiffusionLib.Krylov

end
