/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Eigen
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.ImagSource
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Eigenvalues of (3.11) in a vertical strip have bounded imaginary parts

The second input of the uniform spectral gap of Lam–Lou, Theorem 3.2.5 (item 2), in the resolvent
route: for every `A ≤ B` the eigenvalues `μ` of (3.11) with `A ≤ Re μ ≤ B` satisfy
`|Im μ| ≤ M(A, B)`.

For `N ≥ 1`, component `k` of an eigenfunction `φ = u + i w` solves the scalar equation
`L_k φ_k = μ φ_k + g_k` with the source `g_k = ∑_ℓ c_{kℓ} φ_ℓ`, and
`setting_exists_im_bound_source` (at a common exponent `q`) gives
`|Im μ| ‖φ_k‖_q ≤ C ((1 + |Re μ|) ‖φ_k‖_q + ‖g_k‖_q)`; at a component with the largest norm,
`‖g_k‖_q ≤ K B ‖φ_k‖_q` (`|c_{kℓ}| ≤ B`). For `N = 0`, (3.11) is the matrix problem
`C(0) φ + μ φ = 0`, and the same comparison at the largest component gives the bound.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Sys.sys_exists_im_bound`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (3.11),
  Theorem 3.2.5, pp. 63–64.
-/

public section

open MeasureTheory Filter Set
open Complex (I)
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- A uniform bound for the entries of a coupling matrix continuous on a compact `Ω̄`. -/
theorem exists_coupling_bound (hΩc : IsCompact (closure Ω)) (hC : ContinuousOn C (closure Ω)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k l, ∀ x ∈ closure Ω, |C x k l| ≤ B := by
  have h : ∀ k l, ∃ B : ℝ, ∀ x ∈ closure Ω, ‖C x k l‖ ≤ B := fun k l =>
    hΩc.exists_bound_of_continuousOn ((continuous_id.matrix_elem k l).comp_continuousOn hC)
  choose B hB using h
  refine ⟨∑ k, ∑ l, |B k l|, by positivity, fun k l x hx => ?_⟩
  calc |C x k l| = ‖C x k l‖ := (Real.norm_eq_abs _).symm
    _ ≤ B k l := hB k l x hx
    _ ≤ |B k l| := le_abs_self _
    _ ≤ ∑ l', |B k l'| := Finset.single_le_sum (f := fun l' => |B k l'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ l)
    _ ≤ ∑ k', ∑ l', |B k' l'| := Finset.single_le_sum (f := fun k' => ∑ l', |B k' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)

/-- **Bounded imaginary parts on vertical strips, `N ≥ 1`.** -/
theorem sys_exists_im_bound_of_pos (hK : 1 ≤ K) (hN : 0 < N)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω)) :
    ∀ A B : ℝ, ∃ M : ℝ, ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → A ≤ μ.re → μ.re ≤ B →
      |μ.im| ≤ M := by
  have hj₀ := hset ⟨0, hK⟩
  have hΩo := setting_isOpen hj₀
  have hΩb := setting_isBounded hj₀
  choose q0 hq01 hq0t hS using fun k =>
    setting_exists_im_bound_source (hset k) hN (hp k) (hp0 k)
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := ⟨⟨0, hK⟩, Finset.mem_univ _⟩
  set q := Finset.univ.inf' hne q0 with hq
  have hq1 : 1 < q := (Finset.lt_inf'_iff hne).2 fun k _ => hq01 k
  have hqle : ∀ k, q ≤ q0 k := fun k => Finset.inf'_le _ (Finset.mem_univ k)
  choose Cb hCb using fun k => hS k q hq1 (hqle k)
  obtain ⟨B0, hB0, hB0C⟩ := exists_coupling_bound (setting_isCompact_closure hj₀) hC
  have hCe : ∀ k l, ContinuousOn (fun x => C x k l) (closure Ω) := fun k l =>
    (continuous_id.matrix_elem k l).comp_continuousOn hC
  intro A B
  refine ⟨(∑ k, |Cb k|) * (1 + (|A| + |B|) + K * B0), fun μ hμ hA hB => ?_⟩
  obtain ⟨u, w, ⟨k1, x1, hx1, hne1⟩, h⟩ := hμ
  set φ : Fin K → EuclideanSpace ℝ (Fin N) → ℂ := fun k x => (u k x : ℂ) + I * (w k x : ℂ)
    with hφ
  set E : Fin K → ℝ≥0∞ := fun k => eLpNorm (φ k) q (volume.restrict Ω) with hE
  have hφc : ∀ k, ContinuousOn (φ k) (closure Ω) := fun k =>
    (Complex.continuous_ofReal.comp_continuousOn (h k).1.1).add
      (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn (h k).2.1))
  have hφm : ∀ k, MemLp (φ k) q (volume.restrict Ω) := fun k =>
    (hφc k).memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
      subset_closure q
  have hEt : ∀ k, E k ≠ ∞ := fun k => (hφm k).eLpNorm_lt_top.ne
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ E hne
  have hE1 : E k1 ≠ 0 := by
    intro h0
    rw [hE, eLpNorm_eq_zero_iff (zero_lt_one.trans hq1).ne'] at h0
    have h5 := Measure.eqOn_open_of_ae_eq h0 hΩo ((hφc k1).mono subset_closure)
      continuousOn_const hx1
    have hre : u k1 x1 = 0 := by simpa [φ] using congrArg Complex.re h5
    have him : w k1 x1 = 0 := by simpa [φ] using congrArg Complex.im h5
    rcases hne1 with h | h
    · exact h hre
    · exact h him
  have hn : 0 < (E k0).toReal :=
    ENNReal.toReal_pos (fun h0 => hE1 (le_antisymm ((hk0 k1 (Finset.mem_univ _)).trans
      h0.le) bot_le)) (hEt k0)
  -- the source of component `k0`
  set G : EuclideanSpace ℝ (Fin N) → ℂ := fun x =>
    ((∑ l, C x k0 l * u l x : ℝ) : ℂ) + I * ((∑ l, C x k0 l * w l x : ℝ) : ℂ) with hGdef
  have hG : eLpNorm G q (volume.restrict Ω) ≤ (K : ℝ≥0∞) * (ENNReal.ofReal B0 * E k0) := by
    have e : G = ∑ l, fun x => (C x k0 l : ℂ) * φ l x := by
      funext x
      simp only [hGdef, Finset.sum_apply, φ]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    rw [e]
    refine (eLpNorm_sum_le hq1.le).trans ?_
    calc ∑ l, eLpNorm (fun x => (C x k0 l : ℂ) * φ l x) q (volume.restrict Ω)
        ≤ ∑ _l : Fin K, ENNReal.ofReal B0 * E k0 := by
          refine Finset.sum_le_sum fun l _ => ?_
          refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul
            (((Complex.continuous_ofReal.comp_continuousOn (hCe k0 l)).mul (hφc l)).mono
              subset_closure |>.aestronglyMeasurable hΩo.measurableSet) ?_ q).trans
            (mul_le_mul_right (hk0 l (Finset.mem_univ _)) _)
          filter_upwards [ae_restrict_mem hΩo.measurableSet] with x hx
          change ‖(C x k0 l : ℂ) * φ l x‖ ≤ _
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hB0C _ _ x (subset_closure hx)) (norm_nonneg _)
      _ = (K : ℝ≥0∞) * (ENNReal.ofReal B0 * E k0) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hGr : (eLpNorm G q (volume.restrict Ω)).toReal ≤ K * (B0 * (E k0).toReal) := by
    have hfin : (K : ℝ≥0∞) * (ENNReal.ofReal B0 * E k0) ≠ ∞ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top K)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hEt k0))
    refine (ENNReal.toReal_mono hfin hG).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB0,
      ENNReal.toReal_natCast]
  have hgu : ContinuousOn (fun x => ∑ l, C x k0 l * u l x) (closure Ω) :=
    continuousOn_finsetSum _ fun l _ => (hCe k0 l).mul (h l).1.1
  have hgw : ContinuousOn (fun x => ∑ l, C x k0 l * w l x) (closure Ω) :=
    continuousOn_finsetSum _ fun l _ => (hCe k0 l).mul (h l).2.1
  have hτ : |μ.im| * (E k0).toReal ≤
      Cb k0 * ((1 + |μ.re|) * (E k0).toReal + (eLpNorm G q (volume.restrict Ω)).toReal) :=
    hCb k0 μ.re μ.im (u k0) (w k0) _ _ (h k0).1 (h k0).2 hgu hgw
  have hre : |μ.re| ≤ |A| + |B| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, abs_nonneg B], by linarith [le_abs_self B, abs_nonneg A]⟩
  have hCk : |Cb k0| ≤ ∑ k, |Cb k| :=
    Finset.single_le_sum (f := fun k => |Cb k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k0)
  have hG0 : 0 ≤ (eLpNorm G q (volume.restrict Ω)).toReal := ENNReal.toReal_nonneg
  have key : |μ.im| * (E k0).toReal ≤
      (∑ k, |Cb k|) * (1 + (|A| + |B|) + K * B0) * (E k0).toReal := by
    calc |μ.im| * (E k0).toReal
        ≤ Cb k0 * ((1 + |μ.re|) * (E k0).toReal + (eLpNorm G q (volume.restrict Ω)).toReal) :=
          hτ
      _ ≤ |Cb k0| * ((1 + |μ.re|) * (E k0).toReal +
          (eLpNorm G q (volume.restrict Ω)).toReal) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
      _ ≤ |Cb k0| * ((1 + (|A| + |B|)) * (E k0).toReal + K * (B0 * (E k0).toReal)) := by
          gcongr
      _ ≤ (∑ k, |Cb k|) * ((1 + (|A| + |B|)) * (E k0).toReal + K * (B0 * (E k0).toReal)) :=
          mul_le_mul_of_nonneg_right hCk (by positivity)
      _ = (∑ k, |Cb k|) * (1 + (|A| + |B|) + K * B0) * (E k0).toReal := by ring
  exact le_of_mul_le_mul_right key hn

/-- **Bounded imaginary parts on vertical strips, `N = 0`** (the matrix problem). -/
theorem sys_exists_im_bound_dim_zero {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    {a : Fin K → EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin 0) → ℝ}
    {C : EuclideanSpace ℝ (Fin 0) → Matrix (Fin K) (Fin K) ℝ} (hne : Ω.Nonempty) :
    ∀ A B : ℝ, ∃ M : ℝ, ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → A ≤ μ.re → μ.re ≤ B →
      |μ.im| ≤ M := by
  have hΩ := eq_univ_dim_zero hne
  intro A B
  refine ⟨∑ k, ∑ l, |C 0 k l| + (|A| + |B|), fun μ hμ hA hB => ?_⟩
  obtain ⟨u, w, ⟨k1, x1, -, hne1⟩, h⟩ := hμ
  have hu : ∀ k, μ.im * w k 0 = ∑ l, C 0 k l * u l 0 + μ.re * u k 0 := fun k => by
    have := (isObliqueStrongSolution_dim_zero_iff hΩ _ _).1 (h k).1
    simp only [zero_mul, neg_zero] at this
    linarith
  have hw : ∀ k, μ.im * u k 0 = -(∑ l, C 0 k l * w l 0 + μ.re * w k 0) := fun k => by
    have := (isObliqueStrongSolution_dim_zero_iff hΩ _ _).1 (h k).2
    simp only [zero_mul, neg_zero] at this
    linarith
  set s : Fin K → ℝ := fun k => |u k 0| + |w k 0| with hs
  obtain ⟨k0, -, hk0⟩ := Finset.exists_max_image Finset.univ s ⟨k1, Finset.mem_univ _⟩
  have hx1 : x1 = 0 := eq_zero_dim_zero x1
  have hs1 : 0 < s k1 := by
    rcases hne1 with h1 | h1 <;> rw [hx1] at h1
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 h1) (abs_nonneg _)
    · exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 h1)
  have hs0 : 0 < s k0 := hs1.trans_le (hk0 k1 (Finset.mem_univ _))
  have hsum : ∀ v : Fin K → EuclideanSpace ℝ (Fin 0) → ℝ,
      |∑ l, C 0 k0 l * v l 0| ≤ ∑ l, |C 0 k0 l| * |v l 0| := fun v =>
    (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun l _ => abs_mul _ _)
  have e1 : |μ.im| * |w k0 0| ≤ ∑ l, |C 0 k0 l| * |u l 0| + |μ.re| * |u k0 0| := by
    calc |μ.im| * |w k0 0| = |∑ l, C 0 k0 l * u l 0 + μ.re * u k0 0| := by
          rw [← abs_mul, hu k0]
      _ ≤ |∑ l, C 0 k0 l * u l 0| + |μ.re * u k0 0| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add_left (hsum u) _
  have e2 : |μ.im| * |u k0 0| ≤ ∑ l, |C 0 k0 l| * |w l 0| + |μ.re| * |w k0 0| := by
    calc |μ.im| * |u k0 0| = |∑ l, C 0 k0 l * w l 0 + μ.re * w k0 0| := by
          rw [← abs_mul, hw k0, abs_neg]
      _ ≤ |∑ l, C 0 k0 l * w l 0| + |μ.re * w k0 0| := abs_add_le _ _
      _ ≤ _ := by rw [abs_mul]; exact add_le_add_left (hsum w) _
  have e3 : ∑ l, |C 0 k0 l| * |u l 0| + ∑ l, |C 0 k0 l| * |w l 0| ≤
      (∑ l, |C 0 k0 l|) * s k0 := by
    rw [← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hk0 l (Finset.mem_univ _)) (abs_nonneg _)
  have hre : |μ.re| ≤ |A| + |B| :=
    abs_le.2 ⟨by linarith [neg_abs_le A, abs_nonneg B], by linarith [le_abs_self B, abs_nonneg A]⟩
  have hrow : ∑ l, |C 0 k0 l| ≤ ∑ k, ∑ l, |C 0 k l| :=
    Finset.single_le_sum (f := fun k => ∑ l, |C 0 k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k0)
  have key : |μ.im| * s k0 ≤ (∑ k, ∑ l, |C 0 k l| + (|A| + |B|)) * s k0 := by
    have : |μ.im| * s k0 ≤ (∑ l, |C 0 k0 l|) * s k0 + |μ.re| * s k0 := by
      simp only [hs]
      nlinarith [e1, e2, e3]
    nlinarith [mul_le_mul_of_nonneg_right hrow hs0.le, mul_le_mul_of_nonneg_right hre hs0.le]
  exact le_of_mul_le_mul_right key hs0

/-- **Bounded imaginary parts on vertical strips** for the system (3.11), every `N`: for all
`A ≤ B` there is `M` with `|Im μ| ≤ M` for every eigenvalue `μ` with `A ≤ Re μ ≤ B`. -/
theorem sys_exists_im_bound (hK : 1 ≤ K)
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p k) (frontier Ω))
    (hp0 : ∀ k, ∃ L : ℝ≥0, LipschitzOnWith L (p0 k) (frontier Ω)) :
    ∀ A B : ℝ, ∃ M : ℝ, ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → A ≤ μ.re → μ.re ≤ B →
      |μ.im| ≤ M := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact sys_exists_im_bound_dim_zero (setting_isConnected (hset ⟨0, hK⟩)).nonempty
  · exact sys_exists_im_bound_of_pos hK hN hset hC hp hp0

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
