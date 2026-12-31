/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Portions copyright (c) 2026 The PaperLib contributors: `map_ofReal_pow'` copies the private
`map_ofReal_pow` of `PaperLib/LinearAlgebra/Matrix/PerronReducible.lean`, and the real-to-complex
eigenvector step of `eq_perronRoot_of_isPerronFrobeniusEigenvalue` adapts the proof of
`Matrix.spectralBound_eq_perronRoot_of_nonneg`
(`PaperLib/LinearAlgebra/Matrix/MetzlerSpectral.lean`).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ReactionDiffusionLib.LamLou.Ch03.IsPerronFrobeniusEigenvalue
public import Mathlib.Analysis.Matrix.Normed
public import PaperLib.LinearAlgebra.Matrix.PerronReducible
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import PaperLib.LinearAlgebra.Matrix.MetzlerSpectral

/-!
# The Perron–Frobenius eigenvalue of a nonnegative matrix as a spectral radius (internal)

Lam–Lou, Remark 3.2.7 (p. 65): if `c_{ij} ≥ 0` for all `i, j`, then
`Λ₁(C) = lim_{m→∞} ‖C^m‖^{1/m}` for any matrix norm.

Proof: for an entrywise nonnegative matrix, the Perron–Frobenius eigenvalue is the Perron root
(PaperLib `Matrix.spectralBound_eq_perronRoot_of_nonneg`), which is the Gelfand radius in the
`L^∞` operator norm (`Matrix.perronRoot_eq_gelfandRadius`, Gelfand's formula). Any other norm `q`
on matrices is equivalent to the `L^∞` operator norm (finite dimension: `q` is Lipschitz, and
positive on the compact unit sphere), and `c^{1/m} → 1` for `c > 0`.

## Main statements

* `eq_perronRoot_of_isPerronFrobeniusEigenvalue`: `Λ₁(C) = perronRoot C` for `C ≥ 0`.
* `exists_linfty_equiv`: a norm on `N × N` matrices is equivalent to the `L^∞` operator norm.
* `tendsto_seminorm_pow_rpow`: the statement of Remark 3.2.7.
-/

public section

open Filter Topology Matrix

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

/-- For an entrywise nonnegative matrix, a Perron–Frobenius eigenvalue is the Perron root. -/
theorem eq_perronRoot_of_isPerronFrobeniusEigenvalue {N : ℕ} (hN : 1 ≤ N)
    {C : Matrix (Fin N) (Fin N) ℝ} (hC : ∀ i j, 0 ≤ C i j) {Λ : ℝ}
    (hΛ : IsPerronFrobeniusEigenvalue C Λ) : Λ = Matrix.perronRoot C := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨hsb, hmem, -⟩ := Matrix.spectralBound_eq_perronRoot_of_nonneg (A := C) hC
  have h1 : Matrix.perronRoot C ≤ Λ := by
    simpa using hΛ.2 _ (Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.1 hmem)
  have h2 : Λ ≤ Matrix.spectralBound C := by
    obtain ⟨v, hv0, hCv⟩ := hΛ.1
    have hmemΛ : (Λ : ℂ) ∈ spectrum ℂ (C.map Complex.ofReal) := by
      rw [Matrix.mem_spectrum_iff_exists_mulVec_eq_smul]
      refine ⟨Complex.ofReal ∘ v, fun h => hv0 (funext fun i => ?_), ?_⟩
      · have hi := congrFun h i
        exact Complex.ofReal_injective (by simpa using hi)
      · ext i
        have hi := congrFun hCv i
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Function.comp_apply,
          Pi.smul_apply, smul_eq_mul] at hi ⊢
        exact_mod_cast hi
    simpa using Matrix.re_le_spectralBound hmemΛ
  linarith

/-- Powers commute with the complexification of a real matrix. -/
theorem map_ofReal_pow' {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) (k : ℕ) :
    (A.map Complex.ofReal) ^ k = (A ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

section Linfty

open scoped Matrix.Norms.Operator

/-- The `L^∞` operator norm of a real matrix equals that of its complexification. -/
theorem linfty_norm_map_ofReal {N : ℕ} (A : Matrix (Fin N) (Fin N) ℝ) :
    ‖A.map Complex.ofReal‖ = ‖A‖ := by
  rw [Matrix.linfty_opNorm_def, Matrix.linfty_opNorm_def]
  simp

/-- Gelfand's formula for the Perron root, in the `L^∞` operator norm of real matrices. -/
theorem tendsto_linfty_pow_perronRoot {N : ℕ} (C : Matrix (Fin N) (Fin N) ℝ) :
    Tendsto (fun m : ℕ => ‖C ^ m‖ ^ (1 / (m : ℝ))) atTop (𝓝 (Matrix.perronRoot C)) := by
  have h := tendsto_gelfandRadius (C.map Complex.ofReal)
  rw [← Matrix.perronRoot_eq_gelfandRadius] at h
  refine h.congr fun m => ?_
  rw [map_ofReal_pow', one_div]
  congr 1
  exact linfty_norm_map_ofReal _

/-- A norm `q` on `N × N` real matrices (`N ≥ 1`) is equivalent to the `L^∞` operator norm. -/
theorem exists_linfty_equiv {N : ℕ} (hN : 1 ≤ N) (q : Seminorm ℝ (Matrix (Fin N) (Fin N) ℝ))
    (hq : ∀ A, q A = 0 → A = 0) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ A, c₁ * ‖A‖ ≤ q A ∧ q A ≤ c₂ * ‖A‖ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set c₂ : ℝ := (∑ i, ∑ j, q (Matrix.single i j 1)) + 1 with hc₂
  have hc₂pos : 0 < c₂ := by
    have : 0 ≤ ∑ i, ∑ j, q (Matrix.single i j (1 : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => apply_nonneg _ _
    linarith
  have hup : ∀ A, q A ≤ c₂ * ‖A‖ := by
    intro A
    have hA := Matrix.matrix_eq_sum_single A
    have hsub : ∀ (s : Finset (Fin N)) (g : Fin N → Matrix (Fin N) (Fin N) ℝ),
        q (∑ i ∈ s, g i) ≤ ∑ i ∈ s, q (g i) := fun s g =>
      Finset.le_sum_of_subadditive q (map_zero q).le (map_add_le_add q) s g
    calc q A = q (∑ i, ∑ j, Matrix.single i j (A i j)) := by rw [← hA]
      _ ≤ ∑ i, q (∑ j, Matrix.single i j (A i j)) := hsub _ _
      _ ≤ ∑ i, ∑ j, q (Matrix.single i j (A i j)) :=
          Finset.sum_le_sum fun i _ => hsub _ _
      _ ≤ ∑ i, ∑ j, ‖A‖ * q (Matrix.single i j 1) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have hs : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℝ) := by
            rw [Matrix.smul_single, smul_eq_mul, mul_one]
          rw [hs, map_smul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Matrix.norm_apply_le_linfty_opNorm A i j)
            (apply_nonneg _ _)
      _ = ‖A‖ * ∑ i, ∑ j, q (Matrix.single i j 1) := by
          rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
      _ ≤ c₂ * ‖A‖ := by
          rw [mul_comm c₂]
          exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
  have hcont : Continuous q := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨c₂, hc₂pos.le⟩) fun A B => ?_).continuous
    rw [Real.dist_eq, dist_eq_norm]
    exact (abs_sub_map_le_sub q A B).trans (hup _)
  obtain ⟨A₀, hA₀, hmin⟩ := (isCompact_sphere (0 : Matrix (Fin N) (Fin N) ℝ) 1).exists_isMinOn
    (NormedSpace.sphere_nonempty.2 zero_le_one) hcont.continuousOn
  have hA₀n : ‖A₀‖ = 1 := by simpa using hA₀
  have hc₁ : 0 < q A₀ := by
    refine lt_of_le_of_ne (apply_nonneg _ _) fun h => ?_
    have := hq A₀ h.symm
    rw [this, norm_zero] at hA₀n
    exact zero_ne_one hA₀n
  refine ⟨q A₀, c₂, hc₁, hc₂pos, fun A => ⟨?_, hup A⟩⟩
  rcases eq_or_ne A 0 with rfl | hA
  · simp
  · have hn : 0 < ‖A‖ := norm_pos_iff.2 hA
    have hmem : ‖A‖⁻¹ • A ∈ Metric.sphere (0 : Matrix (Fin N) (Fin N) ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    have h1 := hmin hmem
    have h2 : q A₀ ≤ ‖A‖⁻¹ * q A := by
      have := h1
      simp only [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hn] at this
      exact this
    rw [mul_comm]
    exact (le_inv_mul_iff₀ hn).1 h2

/-- `c^{1/m} → 1` for `c > 0`. -/
theorem tendsto_const_rpow_one_div {c : ℝ} (hc : 0 < c) :
    Tendsto (fun m : ℕ => c ^ (1 / (m : ℝ))) atTop (𝓝 1) := by
  have h0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have := ((Real.continuousAt_const_rpow hc.ne').tendsto).comp h0
  simpa [Function.comp_def] using this

/-- **Lam–Lou, Remark 3.2.7**: for a nonnegative matrix, `Λ₁(C) = lim ‖C^m‖^{1/m}` in any norm. -/
theorem tendsto_seminorm_pow_rpow {N : ℕ} (hN : 1 ≤ N) (C : Matrix (Fin N) (Fin N) ℝ)
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) (hCd : ∀ i, 0 ≤ C i i) {Λ : ℝ}
    (hΛ : IsPerronFrobeniusEigenvalue C Λ) (q : Seminorm ℝ (Matrix (Fin N) (Fin N) ℝ))
    (hq : ∀ A, q A = 0 → A = 0) :
    Tendsto (fun m : ℕ => q (C ^ m) ^ (1 / (m : ℝ))) atTop (𝓝 Λ) := by
  have hnn : ∀ i j, 0 ≤ C i j := fun i j => by
    rcases eq_or_ne i j with rfl | h
    · exact hCd i
    · exact hC i j h
  rw [eq_perronRoot_of_isPerronFrobeniusEigenvalue hN hnn hΛ]
  obtain ⟨c₁, c₂, hc₁, hc₂, hequiv⟩ := exists_linfty_equiv hN q hq
  have hG := tendsto_linfty_pow_perronRoot C
  have hlo : Tendsto (fun m : ℕ => c₁ ^ (1 / (m : ℝ)) * ‖C ^ m‖ ^ (1 / (m : ℝ))) atTop
      (𝓝 (Matrix.perronRoot C)) := by
    simpa using (tendsto_const_rpow_one_div hc₁).mul hG
  have hhi : Tendsto (fun m : ℕ => c₂ ^ (1 / (m : ℝ)) * ‖C ^ m‖ ^ (1 / (m : ℝ))) atTop
      (𝓝 (Matrix.perronRoot C)) := by
    simpa using (tendsto_const_rpow_one_div hc₂).mul hG
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo hhi (fun m => ?_) (fun m => ?_)
  · have hm : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    rw [← Real.mul_rpow hc₁.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (hequiv _).1 hm
  · have hm : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    rw [← Real.mul_rpow hc₂.le (norm_nonneg _)]
    exact Real.rpow_le_rpow (apply_nonneg _ _) (hequiv _).2 hm

end Linfty

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
