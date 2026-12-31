/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Sequences
public import ReactionDiffusionLib.LamLou.Internal.Ch03.MetzlerPerronFrobenius

/-!
# The Perron–Frobenius eigenvalue along a continuous family of cooperative matrices

Matrix facts for the proof of Lam–Lou, Theorem 3.2.8 (p. 65), with `Λ₁(c(x))` the
Perron–Frobenius eigenvalue of Theorem 3.2.6 (`IsPFEigenvalue`, the body of
`IsPerronFrobeniusEigenvalue`):

* every real eigenvalue with a real eigenvector is `≤ Λ₁` (`le_of_isPFEigenvalue`);
* there is a nonnegative eigenvector for an eigenvalue `≥ Λ₁` (`exists_nonneg_eigvec_ge`);
* raising all entries by `τ > 0` gives a positive eigenvector (`exists_pos_eigvec_addConst`);
* if `Λ₁(c(x)) ≤ M` on a compact set, then the real eigenvalues of `c(x) + τ J` are
  `≤ M + η` for `τ` small, uniformly in `x` (`exists_addConst_eig_le`; compactness and closedness
  of the eigenvalue relation, instead of the continuity of the Perron root).

## Main statements

* `IsPFEigenvalue`, `le_of_isPFEigenvalue`, `exists_nonneg_eigvec_ge`,
  `exists_pos_eigvec_addConst`, `exists_addConst_eig_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open Matrix Set Filter Topology Metric
open scoped Matrix

variable {n : ℕ}

/-- `Λ` is the Perron–Frobenius eigenvalue of `C` in the sense of Lam–Lou, Theorem 3.2.6 (the
body of `IsPerronFrobeniusEigenvalue`). -/
@[expose] def IsPFEigenvalue (C : Matrix (Fin n) (Fin n) ℝ) (Λ : ℝ) : Prop :=
  (∃ v : Fin n → ℝ, v ≠ 0 ∧ C *ᵥ v = Λ • v) ∧
    ∀ μ : ℂ, (∃ v : Fin n → ℂ, v ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ v = μ • v) → μ.re ≤ Λ

/-- A real eigenvector gives a complex one. -/
theorem complex_eigen_of_real {C : Matrix (Fin n) (Fin n) ℝ} {μ : ℝ} {v : Fin n → ℝ}
    (hv : v ≠ 0) (h : C *ᵥ v = μ • v) :
    ∃ w : Fin n → ℂ, w ≠ 0 ∧ C.map ((↑) : ℝ → ℂ) *ᵥ w = (μ : ℂ) • w := by
  refine ⟨fun i => (v i : ℂ), fun h0 => hv (funext fun i => ?_), funext fun i => ?_⟩
  · have := congrFun h0 i
    simpa using this
  · have := RingHom.map_mulVec Complex.ofRealHom C v i
    rw [h] at this
    change _ = (C.map ((↑) : ℝ → ℂ) *ᵥ fun i => (v i : ℂ)) i at this
    rw [← this]
    simp

/-- Real eigenvalues are bounded by the Perron–Frobenius eigenvalue. -/
theorem le_of_isPFEigenvalue {C : Matrix (Fin n) (Fin n) ℝ} {Λ : ℝ} (hΛ : IsPFEigenvalue C Λ)
    {μ : ℝ} {v : Fin n → ℝ} (hv : v ≠ 0) (h : C *ᵥ v = μ • v) : μ ≤ Λ := by
  have := hΛ.2 μ (complex_eigen_of_real hv h)
  simpa using this

/-- A nonnegative eigenvector for an eigenvalue `≥ Λ₁` (the spectral bound). -/
theorem exists_nonneg_eigvec_ge (hn : 1 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) {Λ : ℝ} (hΛ : IsPFEigenvalue C Λ) :
    ∃ μ : ℝ, Λ ≤ μ ∧ ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧ a ≠ 0 ∧ C *ᵥ a = μ • a := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hM : C.IsMetzler := hC
  obtain ⟨-, a, ha, ha0, hCa⟩ := hM.exists_mulVec_eq_smul_spectralBound
  obtain ⟨v, hv, hCv⟩ := hΛ.1
  refine ⟨spectralBound C, ?_, a, ha, ha0, hCa⟩
  have := re_le_spectralBound (mem_spectrum_map_ofReal_iff.2 (complex_eigen_of_real hv hCv))
  simpa using this

/-- The matrix with all entries raised by `τ`. -/
theorem addConst_mulVec_apply (C : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) (v : Fin n → ℝ)
    (i : Fin n) : ((C + Matrix.of fun _ _ => τ) *ᵥ v) i = (C *ᵥ v) i + τ * ∑ j, v j := by
  rw [Matrix.add_mulVec, Pi.add_apply]
  simp only [mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]

/-- Raising all entries of a cooperative matrix by `τ > 0` gives a positive eigenvector. -/
theorem exists_pos_eigvec_addConst (hn : 1 ≤ n) {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : ∀ i j, i ≠ j → 0 ≤ C i j) {τ : ℝ} (hτ : 0 < τ) :
    ∃ μ : ℝ, ∃ v : Fin n → ℝ, (∀ i, 0 < v i) ∧ (C + Matrix.of fun _ _ => τ) *ᵥ v = μ • v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  set D := C + Matrix.of fun _ _ => τ with hD
  have hD' : ∀ i j, i ≠ j → 0 ≤ D i j := fun i j hij => by
    simp only [hD, Matrix.add_apply, Matrix.of_apply]; linarith [hC i j hij]
  obtain ⟨μ, -, -, h3⟩ := metzler_perronFrobenius D hD'
  set α := 1 + ∑ i, |D i i| with hα
  have hα0 : 0 < α := by positivity
  have hpos : ∀ i j, 0 < ((α • (1 : Matrix (Fin n) (Fin n) ℝ) + D) ^ 1) i j := by
    intro i j
    rw [pow_one, Matrix.add_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      have : |D i i| ≤ ∑ i, |D i i| := Finset.single_le_sum (f := fun i => |D i i|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      rw [Matrix.one_apply_eq, smul_eq_mul, mul_one]
      linarith [neg_abs_le (D i i)]
    · rw [Matrix.one_apply_ne hij]
      simp only [smul_eq_mul, mul_zero, zero_add, hD, Matrix.add_apply, Matrix.of_apply]
      linarith [hC i j hij]
  obtain ⟨-, -, ⟨v, hv, hDv⟩, -⟩ := h3 ⟨1, le_rfl, α, hα0, hpos⟩
  exact ⟨μ, v, hv, hDv⟩

/-- `‖A v‖ ≤ n B ‖v‖` if all `|A i j| ≤ B`. -/
theorem norm_mulVec_le {A : Matrix (Fin n) (Fin n) ℝ} {B : ℝ} (hB : ∀ i j, |A i j| ≤ B)
    (hB0 : 0 ≤ B) (v : Fin n → ℝ) : ‖A *ᵥ v‖ ≤ n * B * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  simp only [mulVec, dotProduct, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |A i j * v j| ≤ ∑ _j : Fin n, B * ‖v‖ := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        exact mul_le_mul (hB i j) ((Real.norm_eq_abs (v j)) ▸ norm_le_pi_norm v j)
          (abs_nonneg _) hB0
    _ = n * B * ‖v‖ := by simp; ring

/-- **Uniform bound for the real eigenvalues of `c(x) + τ J`.** If `Λ₁(c(x)) ≤ M` on a compact
set where `c` is continuous, then for `τ > 0` small every real eigenvalue (with a real
eigenvector) of `c(x) + τ J` is `≤ M + η`, for every `x` in the set. -/
theorem exists_addConst_eig_le {E : Type*} [PseudoMetricSpace E]
    {S : Set E} (hS : IsCompact S) {C : E → Matrix (Fin n) (Fin n) ℝ} (hC : ContinuousOn C S)
    {Λ : E → ℝ} (hΛ : ∀ x ∈ S, IsPFEigenvalue (C x) (Λ x)) {M : ℝ} (hM : ∀ x ∈ S, Λ x ≤ M)
    {η : ℝ} (hη : 0 < η) :
    ∃ τ > 0, ∀ x ∈ S, ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 →
      (C x + Matrix.of fun _ _ => τ) *ᵥ v = μ • v → μ ≤ M + η := by
  by_contra hcon
  push Not at hcon
  have h1 : ∀ m : ℕ, ∃ x ∈ S, ∃ μ : ℝ, ∃ v : Fin n → ℝ, v ≠ 0 ∧
      (C x + Matrix.of fun _ _ => 1 / ((m : ℝ) + 1)) *ᵥ v = μ • v ∧ M + η < μ :=
    fun m => hcon _ (by positivity)
  choose x hx μ v hv0 hv hμ using h1
  -- entry bound on `S`
  have hent : ∀ i j, ContinuousOn (fun y => C y i j) S := fun i j =>
    (continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hC)
  have hbd : ∃ B, 0 ≤ B ∧ ∀ y ∈ S, ∀ i j, |C y i j| ≤ B := by
    choose B hB using fun i j => hS.exists_bound_of_continuousOn (hent i j)
    refine ⟨∑ i, ∑ j, |B i j|, by positivity, fun y hy i j => ?_⟩
    have h1 := (Real.norm_eq_abs _) ▸ hB i j y hy
    have h2 : |B i j| ≤ ∑ j, |B i j| := Finset.single_le_sum (f := fun j => |B i j|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
    have h3 : ∑ j, |B i j| ≤ ∑ i, ∑ j, |B i j| := Finset.single_le_sum
      (f := fun i => ∑ j, |B i j|) (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
      (Finset.mem_univ i)
    linarith [le_abs_self (B i j)]
  obtain ⟨B, hB0, hB⟩ := hbd
  -- normalized eigenvectors
  set u : ℕ → Fin n → ℝ := fun m => ‖v m‖⁻¹ • v m with hu
  have hvn : ∀ m, 0 < ‖v m‖ := fun m => norm_pos_iff.2 (hv0 m)
  have hun : ∀ m, ‖u m‖ = 1 := fun m => by
    rw [hu, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hvn m).ne']
  have hueq : ∀ m, (C (x m) + Matrix.of fun _ _ => 1 / ((m : ℝ) + 1)) *ᵥ u m = μ m • u m :=
    fun m => by rw [hu, mulVec_smul, hv m, smul_comm]
  have hμb : ∀ m, |μ m| ≤ n * (B + 1) := fun m => by
    have hb : ∀ i j, |((C (x m) + Matrix.of fun _ _ => 1 / ((m : ℝ) + 1) :
        Matrix (Fin n) (Fin n) ℝ)) i j| ≤ B + 1 :=
      fun i j => by
        rw [Matrix.add_apply, Matrix.of_apply]
        refine (abs_add_le _ _).trans (add_le_add (hB _ (hx m) i j) ?_)
        rw [abs_of_pos (by positivity)]
        exact div_le_one_of_le₀ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]) (by positivity)
    have := norm_mulVec_le hb (by linarith) (u m)
    rw [hueq, norm_smul, hun, mul_one, mul_one, Real.norm_eq_abs] at this
    exact this
  -- compactness
  set R : ℝ := n * (B + 1)
  have hK : IsCompact (S ×ˢ (Icc (-R) R ×ˢ sphere (0 : Fin n → ℝ) 1)) :=
    hS.prod (isCompact_Icc.prod (isCompact_sphere _ _))
  obtain ⟨⟨xs, μs, us⟩, ⟨hxs, ⟨-, hus⟩⟩, φ, hφ, hlim⟩ := hK.tendsto_subseq
    (x := fun m => (x m, μ m, u m)) fun m =>
      ⟨hx m, ⟨abs_le.1 (hμb m), by rw [mem_sphere_zero_iff_norm]; exact hun m⟩⟩
  have hxl : Tendsto (fun m => x (φ m)) atTop (𝓝 xs) := (continuous_fst.tendsto _).comp hlim
  have hμl : Tendsto (fun m => μ (φ m)) atTop (𝓝 μs) :=
    ((continuous_fst.comp continuous_snd).tendsto _).comp hlim
  have hul : Tendsto (fun m => u (φ m)) atTop (𝓝 us) :=
    ((continuous_snd.comp continuous_snd).tendsto _).comp hlim
  have hxl' : Tendsto (fun m => x (φ m)) atTop (𝓝[S] xs) :=
    tendsto_nhdsWithin_iff.2 ⟨hxl, Eventually.of_forall fun m => hx (φ m)⟩
  have hτl : Tendsto (fun m => 1 / ((φ m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  -- the limit is an eigenpair of `c(xs)`
  have heig : C xs *ᵥ us = μs • us := by
    funext i
    have hL : Tendsto (fun m => ((C (x (φ m)) + Matrix.of fun _ _ => 1 / ((φ m : ℝ) + 1)) *ᵥ
        u (φ m)) i) atTop (𝓝 ((C xs *ᵥ us) i + 0 * ∑ j, us j)) := by
      simp only [addConst_mulVec_apply]
      simp only [mulVec, dotProduct]
      refine Tendsto.add (tendsto_finsetSum _ fun j _ => Tendsto.mul
        (((hent i j) xs hxs).tendsto.comp hxl') ((continuous_apply j).tendsto _ |>.comp hul))
        (hτl.mul (tendsto_finsetSum _ fun j _ => (continuous_apply j).tendsto _ |>.comp hul))
    have hR : Tendsto (fun m => (μ (φ m) • u (φ m)) i) atTop (𝓝 ((μs • us) i)) := by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact hμl.mul ((continuous_apply i).tendsto _ |>.comp hul)
    have := tendsto_nhds_unique (hL.congr fun m => by rw [hueq]) hR
    rw [zero_mul, add_zero] at this
    exact this
  have hus0 : us ≠ 0 := fun h => by
    rw [mem_sphere_zero_iff_norm, h, norm_zero] at hus
    exact zero_ne_one hus
  have hμs : M + η ≤ μs := ge_of_tendsto hμl (Eventually.of_forall fun m => (hμ (φ m)).le)
  have := (le_of_isPFEigenvalue (hΛ xs hxs) hus0 heig).trans (hM xs hxs)
  linarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
