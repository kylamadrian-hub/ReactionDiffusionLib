/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Caccioppoli

/-!
# Interior `L_2` estimates of all `x`-derivatives of `L`-caloric functions

Infrastructure for Krylov, GSM 96, Lemma 4.2.5 (p. 102), proved directly for `a = a(t)`.

* `caccioppoli`: for `0 < T < S`, `0 < r < R` there is `N = N(d, κ, T, S, r, R)` such that every
  `w` `L`-caloric in `(0, S) × B_R` satisfies `Σ_i ∫_{(0,T) × B_r} |D_i w|² ≤ N ∫_{(0,S) × B_R} w²`.
* `higher_interior`: the same for `D^ι w`, `ι : Fin n → Fin d`, with `N = N(d, κ, n, T, S, r, R)`
  (the `x`-derivatives of `L`-caloric functions are `L`-caloric, `IsCal.dxs`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

theorem integrableOn_cyl_of_continuous {g : ℝ × (Fin d → ℝ) → ℝ} (hg : Continuous g) (S R : ℝ) :
    IntegrableOn g (cyl d S R) := by
  obtain ⟨M, hM⟩ := exists_bound_on_cyl hg S R
  exact Measure.integrableOn_of_bounded (M := M) (volume_cyl_lt_top S R).ne
    hg.aestronglyMeasurable (ae_restrict_of_forall_mem (measurableSet_cyl S R) fun z hz => by
      rw [Real.norm_eq_abs]; exact hM z hz)

/-- **Interior energy estimate.** -/
theorem caccioppoli {κ : ℝ} (hκ : 0 < κ) {T S r R : ℝ} (hT : 0 < T) (hTS : T < S) (hr : 0 < r)
    (hrR : r < R) :
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ w : ℝ × (Fin d → ℝ) → ℝ, IsCal a S R w →
        ∑ i, ∫ z in cyl d T r, dd (dirX i) w z ^ 2 ≤ N * ∫ z in cyl d S R, w z ^ 2 := by
  obtain ⟨φ, C, hC, hφ, hφ1⟩ := exists_cylCutoff (d := d) hTS hr hrR
  set K := 2 * C + d * (4 / κ) * (κ⁻¹ * C * d) ^ 2
  refine ⟨κ⁻¹ * K, by positivity, fun a ha w hw => ?_⟩
  have hS : 0 < S := hT.trans hTS
  have hE := cal_energy_estimate hκ ha hS hC hw hφ
  have hwic : ∀ i, Continuous (dd (dirX i) w) := fun i => (contDiff_dd hw.1 _).continuous
  have hφc : Continuous φ := hφ.smooth.continuous
  have hcont : Continuous fun z => φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 := by
    have := hwic; fun_prop
  have hφ0 : ∀ z : ℝ × (Fin d → ℝ), z.2 ∉ eBall d R → φ z = 0 := fun z hz => by
    by_contra h; exact hz (hφ.mem_of_ne_zero z h)
  have hint : IntegrableOn (fun z => φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2) (slab d S) :=
    integrableOn_slab_cont (R := R) hcont fun z hz => by simp [hφ0 z hz]
  have h1 : ∑ i, ∫ z in cyl d T r, dd (dirX i) w z ^ 2 =
      ∫ z in cyl d T r, φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 := by
    rw [← integral_finsetSum (f := fun i z => dd (dirX i) w z ^ 2) _ fun i _ =>
      integrableOn_cyl_of_continuous (g := fun z => dd (dirX i) w z ^ 2) ((hwic i).pow 2) T r]
    refine setIntegral_congr_fun (measurableSet_cyl T r) fun z hz => ?_
    simp [hφ1 z hz]
  have h2 : ∫ z in cyl d T r, φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 ≤
      ∫ z in slab d S, φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 :=
    setIntegral_mono_set hint (ae_of_all _ fun z => by positivity)
      (Eventually.of_forall (cyl_subset_slab (d := d) S R |>.trans' (cyl_mono hTS.le hrR.le)))
  rw [h1]
  calc _ ≤ ∫ z in slab d S, φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2 := h2
    _ = κ⁻¹ * (κ * ∫ z in slab d S, φ z ^ 2 * ∑ i, dd (dirX i) w z ^ 2) := by
        field_simp
    _ ≤ κ⁻¹ * (K * ∫ z in cyl d S R, w z ^ 2) := by gcongr
    _ = κ⁻¹ * K * ∫ z in cyl d S R, w z ^ 2 := by ring

/-- **Interior estimates of all `x`-derivatives.** -/
theorem higher_interior {κ : ℝ} (hκ : 0 < κ) (n : ℕ) :
    ∀ {T S r R : ℝ}, 0 < T → T < S → 0 < r → r < R →
    ∃ N, 0 ≤ N ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ w : ℝ × (Fin d → ℝ) → ℝ, IsCal a S R w → ∀ ι : Fin n → Fin d,
        ∫ z in cyl d T r, dxs ι w z ^ 2 ≤ N * ∫ z in cyl d S R, w z ^ 2 := by
  induction n with
  | zero =>
    intro T S r R hT hTS hr hrR
    refine ⟨1, zero_le_one, fun a ha w hw ι => ?_⟩
    rw [one_mul, dxs_zero]
    exact setIntegral_mono_set (integrableOn_cyl_of_continuous (hw.1.continuous.pow 2) S R)
      (ae_of_all _ fun z => sq_nonneg _) (Eventually.of_forall (cyl_mono hTS.le hrR.le))
  | succ n ih =>
    intro T S r R hT hTS hr hrR
    set T' := (T + S) / 2
    set r' := (r + R) / 2
    obtain ⟨N1, hN1, h1⟩ := caccioppoli (d := d) hκ hT (show T < T' by simp only [T']; linarith)
      hr (show r < r' by simp only [r']; linarith)
    obtain ⟨N2, hN2, h2⟩ := ih (show 0 < T' by simp only [T']; linarith)
      (show T' < S by simp only [T']; linarith) (show 0 < r' by simp only [r']; linarith)
      (show r' < R by simp only [r']; linarith)
    refine ⟨N1 * N2, by positivity, fun a ha w hw ι => ?_⟩
    have hg := (hw.dxs (Fin.tail ι)).mono (show T' ≤ S by simp only [T']; linarith)
      (show r' ≤ R by simp only [r']; linarith)
    have hc := h1 a ha _ hg
    have hsingle : ∫ z in cyl d T r, dxs ι w z ^ 2 ≤
        ∑ i, ∫ z in cyl d T r, dd (dirX i) (dxs (Fin.tail ι) w) z ^ 2 :=
      Finset.single_le_sum (f := fun i => ∫ z in cyl d T r, dd (dirX i) (dxs (Fin.tail ι) w) z ^ 2)
        (fun i _ => integral_nonneg fun z => sq_nonneg _) (Finset.mem_univ (ι 0))
    calc _ ≤ _ := hsingle
      _ ≤ N1 * ∫ z in cyl d T' r', dxs (Fin.tail ι) w z ^ 2 := hc
      _ ≤ N1 * (N2 * ∫ z in cyl d S R, w z ^ 2) := by gcongr; exact h2 a ha w hw _
      _ = N1 * N2 * ∫ z in cyl d S R, w z ^ 2 := by ring

end ReactionDiffusionLib.Krylov

end
