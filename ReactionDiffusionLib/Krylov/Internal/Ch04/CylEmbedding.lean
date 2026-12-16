/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SliceEmbedding

/-!
# A Sobolev bound on cylinders with one time derivative

Infrastructure for Krylov, GSM 96, Lemma 4.2.5 (p. 102). For a smooth `g(t, x)` and
`(t, x) ∈ (0, 1) × B_1` (`cyl_embedding`):

`|g(t, x)| ≤ N Σ_{l ≤ d} Σ_{|ι| = l} ∫_{(0,S') × B_{R'}} (|D^ι g| + |D^ι g_t|)`,

with `N = N(d, S', R')`, `S', R' > 1`: the fundamental theorem of calculus in `t` (with a cut-off
equal to `1` on `(-∞, 1]` and vanishing at `S'`), then the bound in `x` on each time slice
(`slice_embedding`), then Fubini.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem volume_restrict_cyl (S R : ℝ) :
    (volume.restrict (cyl d S R) : Measure (ℝ × (Fin d → ℝ))) =
      (volume.restrict (Ioo 0 S)).prod (volume.restrict (eBall d R)) := by
  rw [Measure.prod_restrict]; rfl

/-- Fubini on a cylinder for continuous functions. -/
theorem cyl_fubini {S R : ℝ} {F : ℝ × (Fin d → ℝ) → ℝ} (hF : Continuous F) :
    IntegrableOn (fun s => ∫ y in eBall d R, F (s, y)) (Ioo 0 S) ∧
      ∫ s in Ioo 0 S, ∫ y in eBall d R, F (s, y) = ∫ z in cyl d S R, F z := by
  have hi : Integrable F ((volume.restrict (Ioo 0 S)).prod (volume.restrict (eBall d R))) := by
    rw [← volume_restrict_cyl]; exact integrableOn_cyl_of_continuous hF S R
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [volume_restrict_cyl, integral_prod F hi]

/-- **The fundamental theorem of calculus in `t`.** -/
theorem abs_le_integral_time {S' : ℝ} (hS' : 1 < S') :
    ∃ C, 0 ≤ C ∧ ∀ g : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g → ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      |g (t, x)| ≤ ∫ s in Ioo 0 S', (C * |g (s, x)| + |dd dirT g (s, x)|) := by
  obtain ⟨C, hC, hCb⟩ := exists_deriv_cut_le hS'
  refine ⟨C, hC, fun g hg t ht x => ?_⟩
  have hgd := differentiable_of_smooth hg
  have hcd : Differentiable ℝ (cut 1 S') := (contDiff_cut 1 S').differentiable (by simp)
  have hgc : Continuous fun s => g (s, x) := hg.continuous.comp (by fun_prop)
  have hgtc : Continuous fun s => dd dirT g (s, x) :=
    (contDiff_dd hg _).continuous.comp (by fun_prop)
  have hdc : Continuous (deriv (cut 1 S')) := (contDiff_cut 1 S').continuous_deriv (by simp)
  set φ' : ℝ → ℝ := fun s => deriv (cut 1 S') s * g (s, x) + cut 1 S' s * dd dirT g (s, x)
  have hφ'c : Continuous φ' := (hdc.mul hgc).add ((contDiff_cut 1 S').continuous.mul hgtc)
  have hderiv : ∀ s, HasDerivAt (fun s => cut 1 S' s * g (s, x)) (φ' s) s := fun s =>
    (hcd s).hasDerivAt.mul (hasDerivAt_dd_time hgd x s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := t) (b := S')
    (fun s _ => hderiv s) (hφ'c.intervalIntegrable _ _)
  have h1 : cut 1 S' S' = 0 := cut_eq_zero hS' le_rfl
  have h2 : cut 1 S' t = 1 := cut_eq_one hS' ht.2.le
  simp only [h1, h2, zero_mul, one_mul, zero_sub] at hftc
  have htS : t ≤ S' := ht.2.le.trans hS'.le
  have hbound : ∀ s, |φ' s| ≤ C * |g (s, x)| + |dd dirT g (s, x)| := by
    intro s
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hCb s) (abs_nonneg _)
    · rw [abs_mul, abs_of_nonneg (cut_nonneg _ _ _)]
      exact mul_le_of_le_one_left (abs_nonneg _) (cut_le_one _ _ _)
  have hrc : Continuous fun s => C * |g (s, x)| + |dd dirT g (s, x)| :=
    (continuous_const.mul hgc.abs).add hgtc.abs
  calc |g (t, x)| = |∫ s in t..S', φ' s| := by rw [hftc, abs_neg]
    _ ≤ ∫ s in t..S', |φ' s| := intervalIntegral.abs_integral_le_integral_abs htS
    _ ≤ ∫ s in t..S', (C * |g (s, x)| + |dd dirT g (s, x)|) :=
        intervalIntegral.integral_mono_on htS (hφ'c.abs.intervalIntegrable _ _)
          (hrc.intervalIntegrable _ _) fun s _ => hbound s
    _ ≤ ∫ s in (0 : ℝ)..S', (C * |g (s, x)| + |dd dirT g (s, x)|) :=
        intervalIntegral.integral_mono_interval ht.1.le htS le_rfl
          (ae_of_all _ fun s => by positivity) (hrc.intervalIntegrable _ _)
    _ = ∫ s in Ioo 0 S', (C * |g (s, x)| + |dd dirT g (s, x)|) := by
        rw [intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- **Sobolev bound on the cylinder.** -/
theorem cyl_embedding {S' R' : ℝ} (hS' : 1 < S') (hR' : 1 < R') :
    ∃ N, 0 ≤ N ∧ ∀ g : ℝ × (Fin d → ℝ) → ℝ, ContDiff ℝ ∞ g → ∀ z ∈ cyl d 1 1,
      |g z| ≤ N * ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d,
        ∫ z in cyl d S' R', (|dxs ι g z| + |dxs ι (dd dirT g) z|) := by
  obtain ⟨Nx, hNx, hx⟩ := slice_embedding (d := d) hR'
  obtain ⟨C, hC, ht⟩ := abs_le_integral_time (d := d) hS'
  refine ⟨(C + 1) * Nx, by positivity, fun g hg z hz => ?_⟩
  obtain ⟨t, x⟩ := z
  obtain ⟨htI, hxB⟩ := hz
  have hgt := contDiff_dd hg dirT
  -- abbreviations for the slice sums
  have hcont : ∀ (f : ℝ × (Fin d → ℝ) → ℝ), ContDiff ℝ ∞ f → ∀ (l : ℕ) (ι : Fin l → Fin d),
      Continuous fun z => |dxs ι f z| := fun f hf l ι => (contDiff_dxs hf ι).continuous.abs
  set A : (ℝ × (Fin d → ℝ) → ℝ) → ℝ → ℝ := fun f s =>
    ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d, ∫ y in eBall d R', |dxs ι f (s, y)|
  have hAint : ∀ f, ContDiff ℝ ∞ f → IntegrableOn (A f) (Ioo 0 S') ∧
      ∫ s in Ioo 0 S', A f s = ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d,
        ∫ z in cyl d S' R', |dxs ι f z| := by
    intro f hf
    have hfub := fun l (ι : Fin l → Fin d) => cyl_fubini (S := S') (R := R') (hcont f hf l ι)
    refine ⟨integrable_finsetSum _ fun l _ => integrable_finsetSum _ fun ι _ => (hfub l ι).1,
      ?_⟩
    rw [integral_finsetSum _ fun l _ => integrable_finsetSum _ fun ι _ => (hfub l ι).1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [integral_finsetSum _ fun ι _ => (hfub l ι).1]
    exact Finset.sum_congr rfl fun ι _ => (hfub l ι).2
  obtain ⟨hA1, hA1'⟩ := hAint g hg
  obtain ⟨hA2, hA2'⟩ := hAint _ hgt
  have hcg : Continuous fun s => C * |g (s, x)| + |dd dirT g (s, x)| :=
    (continuous_const.mul (hg.continuous.comp (by fun_prop)).abs).add
      ((hgt.continuous.comp (by fun_prop)).abs)
  have hstep : ∫ s in Ioo 0 S', (C * |g (s, x)| + |dd dirT g (s, x)|) ≤
      ∫ s in Ioo 0 S', (C * Nx * A g s + Nx * A (dd dirT g) s) := by
    refine setIntegral_mono_on (hcg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      ((hA1.const_mul (C * Nx)).add (hA2.const_mul Nx)) measurableSet_Ioo fun s _ => ?_
    have e1 := hx g hg s x hxB
    have e2 := hx _ hgt s x hxB
    have : C * |g (s, x)| ≤ C * (Nx * A g s) := mul_le_mul_of_nonneg_left e1 hC
    simp only [A] at this e2 ⊢
    nlinarith
  have hsplit : ∀ (l : ℕ) (ι : Fin l → Fin d), ∫ z in cyl d S' R', (|dxs ι g z| +
      |dxs ι (dd dirT g) z|) = (∫ z in cyl d S' R', |dxs ι g z|) +
        ∫ z in cyl d S' R', |dxs ι (dd dirT g) z| := fun l ι =>
    integral_add (integrableOn_cyl_of_continuous (hcont g hg l ι) S' R')
      (integrableOn_cyl_of_continuous (hcont _ hgt l ι) S' R')
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [integral_add (hA1.const_mul _) (hA2.const_mul _), integral_const_mul, integral_const_mul,
    hA1', hA2'] at hstep
  have hP : 0 ≤ ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d,
      ∫ z in cyl d S' R', |dxs ι g z| :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun ι _ => integral_nonneg fun _ => abs_nonneg _
  have hQ : 0 ≤ ∑ l ∈ Finset.range (d + 1), ∑ ι : Fin l → Fin d,
      ∫ z in cyl d S' R', |dxs ι (dd dirT g) z| :=
    Finset.sum_nonneg fun l _ => Finset.sum_nonneg fun ι _ => integral_nonneg fun _ => abs_nonneg _
  have h1 := (ht g hg t htI x).trans hstep
  nlinarith [mul_nonneg hNx hP, mul_nonneg (mul_nonneg hC hNx) hQ]

end ReactionDiffusionLib.Krylov

end
