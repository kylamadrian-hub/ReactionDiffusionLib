/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Shear
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Conormal

/-!
# Reduction of the general constant oblique direction to the Neumann condition

Our own result (not a book statement). Let `ℓ ∈ ℝ^d` be a **constant** vector with `ℓ^k ≠ 0`
(not necessarily conormal) and `a = a(t)`. The shear `S` (`y^j = x^j − (ℓ^j/ℓ^k) x^k`,
`y^k = x^k`; `shearMat k ℓ (−1)`) preserves `Q = {t > T, x^k > 0}` and Lebesgue measure, satisfies
`S ℓ = ℓ^k e_k`, and conjugates the oblique reflection `R_ℓ` to the reflection `σ_k` of `x^k`.
Writing `u = w ∘ S`:
* `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` iff `w ∈ W^{1,2}_p(ℝ^{d+1}_T)`;
* `u` is `R_ℓ`-invariant (the encoding of `D_ℓ u = 0` on `{x^k = 0}` used in `Conormal`) iff
  `w` is even in `x^k` (the encoding of `D_k w = 0` used in `HalfSpaceNeumann`);
* `u_t + a^{ij} D_{ij} u − λu = (w_t + ã^{ij} D_{ij} w − λw) ∘ S` with `ã = S a Sᵀ`
  (`shearCoeff k ℓ a`);
* the `L_p(Q)` norms of `u_t`, `u`, the residual agree with those of `w`, and
  `|D²u| ≤ C_ℓ |D²w| ∘ S` with `C_ℓ = d (∑_{i,j} |S^{ij}|)²`.

Hence (`halfSpaceOblique_of_neumannCoeff`) the oblique problem for `(a, ℓ)` in the invariant
encoding — exactly the statement `HalfSpaceConormalW12p p k ℓ a λ T`, whose definition does not
involve the conormal hypothesis — follows from the **Neumann problem for the sheared coefficients
`ã`** in the evenness encoding (`HalfSpaceNeumannW12p p k ã λ T N`), with constant
`(1 + C_ℓ) N`. In general `ã^{kj} ≠ 0` for `j ≠ k` (for symmetric `a` they vanish iff `ℓ` is
conormal), so the hypothesis is the half-space Neumann problem for coefficients that are not
block diagonal, which `HalfSpaceNeumann` does not cover.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `a^{jm} D_{jm} (u ∘ Φ_M) = (b^{in} D_{in} u) ∘ Φ_M` when `M a Mᵀ = b`. -/
theorem modelOp_hessComp_conj (a b : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (M : Matrix (Fin d) (Fin d) ℝ) (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ)
    (z : ℝ × (Fin d → ℝ))
    (hconj : ∀ i n, ∑ j, ∑ m, M i j * a z.1 j m * M n m = b z.1 i n) :
    modelOp a (hessComp M uxx) z = modelOp b uxx (linX M z) := by
  set G : Fin d → Fin d → Fin d → Fin d → ℂ := fun j m i n =>
    ((M i j * a z.1 j m * M n m : ℝ) : ℂ) * uxx i n (linX M z) with hG
  unfold modelOp hessComp
  simp only [linX_fst]
  calc ∑ j, ∑ m, (a z.1 j m : ℂ) * ∑ i, (M i j : ℂ) * ∑ n, (M n m : ℂ) * uxx i n (linX M z)
      = ∑ j, ∑ m, ∑ i, ∑ n, G j m i n := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hG]
        push_cast
        ring
    _ = ∑ j, ∑ i, ∑ m, ∑ n, G j m i n :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ m, ∑ n, G j m i n := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ n, ∑ m, G j m i n :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ n, ∑ j, ∑ m, G j m i n :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ n, (b z.1 i n : ℂ) * uxx i n (linX M z) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        rw [← hconj i n, hG]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]

theorem norm_le_hessNorm {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) (i n : Fin d) :
    ‖uxx i n z‖ ≤ hessNorm uxx z := by
  unfold hessNorm
  refine Real.le_sqrt_of_sq_le ?_
  calc ‖uxx i n z‖ ^ 2 ≤ ∑ m, ‖uxx i m z‖ ^ 2 :=
        Finset.single_le_sum (f := fun m => ‖uxx i m z‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ n)
    _ ≤ ∑ j, ∑ m, ‖uxx j m z‖ ^ 2 :=
        Finset.single_le_sum (f := fun j => ∑ m, ‖uxx j m z‖ ^ 2)
          (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (Finset.mem_univ i)

/-- `∑_{i,j} |M^{ij}|`. -/
noncomputable def absSum (M : Matrix (Fin d) (Fin d) ℝ) : ℝ := ∑ i, ∑ j, |M i j|

theorem absSum_nonneg (M : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ absSum M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem sum_abs_col_le (M : Matrix (Fin d) (Fin d) ℝ) (j : Fin d) :
    ∑ i, |M i j| ≤ absSum M :=
  Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => |M i j|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

/-- `|D²(u ∘ Φ_M)| ≤ d (∑|M^{ij}|)² |D²u| ∘ Φ_M` (pointwise, for the chain-rule Hessian). -/
theorem hessNorm_hessComp_le (M : Matrix (Fin d) (Fin d) ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    hessNorm (hessComp M uxx) z ≤ (d * absSum M ^ 2) * hessNorm uxx (linX M z) := by
  set H := hessNorm uxx (linX M z)
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hA := absSum_nonneg M
  have hent : ∀ j m, ‖hessComp M uxx j m z‖ ≤ absSum M ^ 2 * H := by
    intro j m
    unfold hessComp
    calc ‖∑ i, (M i j : ℂ) * ∑ n, (M n m : ℂ) * uxx i n (linX M z)‖
        ≤ ∑ i, |M i j| * ∑ n, |M n m| * H := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
            (Finset.sum_le_sum fun n _ => ?_)) (abs_nonneg _)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (norm_le_hessNorm uxx _ i n) (abs_nonneg _)
      _ = (∑ i, |M i j|) * (∑ n, |M n m|) * H := by
          rw [mul_assoc, ← Finset.sum_mul (s := Finset.univ) (f := fun n => |M n m|) (a := H)]
          exact (Finset.sum_mul _ _ _).symm
      _ ≤ absSum M * absSum M * H :=
          mul_le_mul_of_nonneg_right (mul_le_mul (sum_abs_col_le M j) (sum_abs_col_le M m)
            (Finset.sum_nonneg fun _ _ => abs_nonneg _) hA) hH
      _ = absSum M ^ 2 * H := by ring
  have hsum : ∑ j, ∑ m, ‖hessComp M uxx j m z‖ ^ 2 ≤ ((d * absSum M ^ 2) * H) ^ 2 := by
    calc ∑ j, ∑ m, ‖hessComp M uxx j m z‖ ^ 2
        ≤ ∑ _j : Fin d, ∑ _m : Fin d, (absSum M ^ 2 * H) ^ 2 :=
          Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun m _ =>
            pow_le_pow_left₀ (norm_nonneg _) (hent j m) 2
      _ = ((d * absSum M ^ 2) * H) ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  exact Real.sqrt_le_iff.2 ⟨by positivity, hsum⟩

/-! ### The shear transfer -/

section Transfer

variable {k : Fin d} {ℓ : Fin d → ℝ}

theorem shear_mul_inv (k : Fin d) (ℓ : Fin d → ℝ) : shearMat k ℓ (-1) * shearMat k ℓ 1 = 1 := by
  simpa using shearMat_mul_neg k ℓ (-1)

theorem shear_inv_mul (k : Fin d) (ℓ : Fin d → ℝ) : shearMat k ℓ 1 * shearMat k ℓ (-1) = 1 :=
  shearMat_mul_neg k ℓ 1

theorem linX_shear_inv_shear (k : Fin d) (ℓ : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) :
    linX (shearMat k ℓ 1) (linX (shearMat k ℓ (-1)) z) = z := by
  rw [linX_linX, shear_inv_mul]; simp [linX]

theorem linX_shear_shear_inv (k : Fin d) (ℓ : Fin d → ℝ) (z : ℝ × (Fin d → ℝ)) :
    linX (shearMat k ℓ (-1)) (linX (shearMat k ℓ 1) z) = z := by
  rw [linX_linX, shear_mul_inv]; simp [linX]

/-- `S R_ℓ = σ_k S` on `ℝ × ℝ^d`. -/
theorem linX_shear_obliqueRefl (hℓ : ℓ k ≠ 0) (z : ℝ × (Fin d → ℝ)) :
    linX (shearMat k ℓ (-1)) (linX (obliqueRefl k ℓ) z) =
      reflZ k (linX (shearMat k ℓ (-1)) z) := by
  rw [← linX_reflMat]
  simp only [linX, shear_obliqueRefl hℓ]

/-- `S⁻¹ σ_k = R_ℓ S⁻¹` on `ℝ × ℝ^d`. -/
theorem linX_shearInv_reflZ (hℓ : ℓ k ≠ 0) (z : ℝ × (Fin d → ℝ)) :
    linX (shearMat k ℓ 1) (reflZ k z) = linX (obliqueRefl k ℓ) (linX (shearMat k ℓ 1) z) := by
  rw [← linX_reflMat]
  simp only [linX, obliqueRefl_shearInv hℓ]

/-- **Shear transfer of `W^{1,2}_p`.** For `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, `w = u ∘ S⁻¹` is in
`W^{1,2}_p(ℝ^{d+1}_T)` with Hessian `hessComp S⁻¹ D²u`, and `D²u = hessComp S (D²w)` a.e. -/
theorem shear_transfer {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin d) (ℓ : Fin d → ℝ) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    IsW12pSobolev p (halfSpace d T) (fun z => u (linX (shearMat k ℓ 1) z))
      (fun z => ut (linX (shearMat k ℓ 1) z))
      (fun j z => ∑ i, (shearMat k ℓ 1 i j : ℂ) * ux i (linX (shearMat k ℓ 1) z))
      (hessComp (shearMat k ℓ 1) uxx) ∧
    ∀ i j, uxx i j =ᵐ[volume.restrict (halfSpace d T)]
      hessComp (shearMat k ℓ (-1)) (hessComp (shearMat k ℓ 1) uxx) i j := by
  have hΩ := isOpen_halfSpace d T
  have h1 := IsW12pSobolev.comp_linX hΩ hu (shear_inv_mul k ℓ) (shear_mul_inv k ℓ)
    (abs_det_shearMat k ℓ 1)
  rw [preimage_shear_halfSpace] at h1
  refine ⟨h1, ?_⟩
  have h2 := IsW12pSobolev.comp_linX hΩ h1 (shear_mul_inv k ℓ) (shear_inv_mul k ℓ)
    (abs_det_shearMat k ℓ (-1))
  rw [preimage_shear_halfSpace] at h2
  have h3 := HalfSpaceNeumann.IsW12pSobolev.congr_ae h2 (u' := u)
    (Eventually.of_forall fun z => by simp only [linX_shear_inv_shear])
  exact (IsW12pSobolev.ae_eq hp hΩ hu h3).2.2

/-- The residual identity `(u_t + a^{ij} D_{ij} u − λu)(z) = (w_t + ã^{ij} D_{ij} w − λw)(S z)`,
`w = u ∘ S⁻¹`, `ã = S a Sᵀ`. -/
theorem shear_resid {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin d) (ℓ : Fin d → ℝ)
    (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    ∀ᵐ z ∂volume.restrict (halfSpace d T),
      modelOp a uxx z + ut z - (lam : ℂ) * u z =
        modelOp (shearCoeff k ℓ a) (hessComp (shearMat k ℓ 1) uxx)
            (linX (shearMat k ℓ (-1)) z) +
          ut (linX (shearMat k ℓ 1) (linX (shearMat k ℓ (-1)) z)) -
          (lam : ℂ) * u (linX (shearMat k ℓ 1) (linX (shearMat k ℓ (-1)) z)) := by
  have hrel := (shear_transfer hp k ℓ hu).2
  filter_upwards [ae_all_iff.2 fun i => ae_all_iff.2 fun j => hrel i j] with z hz
  rw [← modelOp_hessComp_conj a (shearCoeff k ℓ a) (shearMat k ℓ (-1)) _ z fun i n => rfl,
    linX_shear_inv_shear]
  congr 2
  unfold modelOp
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hz i j]

end Transfer

/-! ### The oblique problem from the Neumann problem for the sheared coefficients -/

/-- The constant `C_ℓ = d (∑_{i,j} |S^{ij}|)²` of the Hessian comparison for the shear. -/
noncomputable def shearConst (k : Fin d) (ℓ : Fin d → ℝ) : ℝ :=
  d * absSum (shearMat k ℓ (-1)) ^ 2

theorem shearConst_nonneg (k : Fin d) (ℓ : Fin d → ℝ) : 0 ≤ shearConst k ℓ := by
  unfold shearConst; positivity

/-- **General constant oblique direction from the Neumann problem for `ã = S a Sᵀ`** (our own
result). Let `p ∈ (1, ∞)`, `ℓ^k ≠ 0` (`ℓ` constant, not necessarily conormal), `a` arbitrary,
`λ ∈ ℝ`, `T ∈ [−∞, ∞)`. If the half-space Neumann problem (evenness encoding, equation on `Q`)
holds for the sheared coefficients `shearCoeff k ℓ a` with constant `N`, then the oblique
problem `u_t + a^{ij} D_{ij} u − λu = f` in `Q`, `D_ℓ u = 0` on `{x^k = 0}` (invariance under
the oblique reflection `R_ℓ`, the encoding of `HalfSpaceConormalW12p`) is uniquely solvable
with the estimate, constant `(1 + C_ℓ) N`. -/
theorem halfSpaceOblique_of_neumannCoeff {p : ℝ≥0∞} (hp : 1 < p) {k : Fin d}
    {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (T : WithBot ℝ) {N : ℝ≥0} (hNeu : HalfSpaceNeumannW12p p k (shearCoeff k ℓ a) lam T N) :
    HalfSpaceConormalW12p p k ℓ a lam T ((1 + (shearConst k ℓ).toNNReal) * N) := by
  have hp1 : 1 ≤ p := hp.le
  have hSSi := shear_mul_inv k ℓ
  have hSiS := shear_inv_mul k ℓ
  have dS := abs_det_shearMat k ℓ (-1)
  have dSi := abs_det_shearMat k ℓ 1
  have pQS : linX (shearMat k ℓ (-1)) ⁻¹' neumannCyl k T = neumannCyl k T :=
    preimage_shear_neumannCyl k ℓ _ T
  have pQSi : linX (shearMat k ℓ 1) ⁻¹' neumannCyl k T = neumannCyl k T :=
    preimage_shear_neumannCyl k ℓ _ T
  have pHS : linX (shearMat k ℓ (-1)) ⁻¹' halfSpace d T = halfSpace d T :=
    preimage_shear_halfSpace k ℓ _ T
  have pHSi : linX (shearMat k ℓ 1) ⁻¹' halfSpace d T = halfSpace d T :=
    preimage_shear_halfSpace k ℓ _ T
  have hQH : volume.restrict (neumannCyl k T) ≤ volume.restrict (halfSpace d T) :=
    Measure.restrict_mono (neumannCyl_subset k T) le_rfl
  -- evenness of `u ∘ (shearMat k ℓ (-1))⁻¹` from `R_ℓ`-invariance of `u`
  have hEven : ∀ u : ℝ × (Fin d → ℝ) → ℂ,
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace d T)] u →
      (fun z => (fun y => u (linX (shearMat k ℓ 1) y)) (reflZ k z))
        =ᵐ[volume.restrict (halfSpace d T)]
        fun y => u (linX (shearMat k ℓ 1) y) := fun u he => by
    have h := ae_comp_linX hSiS hSSi dSi (halfSpace d T) he
    rw [pHSi] at h
    filter_upwards [h] with z hz
    simp only [linX_shearInv_reflZ hℓ]
    exact hz
  refine ⟨fun f hf => ?_, fun u ut ux uxx hu he => ?_⟩
  · -- existence and uniqueness
    have hF : MemLp (fun y => f (linX (shearMat k ℓ 1) y)) p
        (volume.restrict (neumannCyl k T)) := by
      have h := (memLp_comp_linX_iff hSiS hSSi dSi (neumannCyl k T) (g := f) (p := p)).2 hf
      rwa [pQSi] at h
    obtain ⟨w, wt, wx, wxx, hw, hwe, hwF, hwuniq⟩ := hNeu.1 _ hF
    have hu := IsW12pSobolev.comp_linX (isOpen_halfSpace d T) hw hSSi hSiS dS
    rw [pHS] at hu
    refine ⟨_, _, _, _, hu, ?_, ?_, fun u' ut' ux' uxx' hu' he' hf' => ?_⟩
    · have h := ae_comp_linX hSSi hSiS dS (halfSpace d T) hwe
      rw [pHS] at h
      filter_upwards [h] with z hz
      simp only [linX_shear_obliqueRefl hℓ]
      exact hz
    · have h := ae_comp_linX hSSi hSiS dS (neumannCyl k T) hwF
      rw [pQS] at h
      filter_upwards [h] with z hz
      have hm := modelOp_hessComp_conj a (shearCoeff k ℓ a) (shearMat k ℓ (-1)) wxx z fun i n => rfl
      unfold hessComp at hm
      rw [hm, hz, linX_shear_inv_shear]
    · obtain ⟨hw', -⟩ := shear_transfer hp1 k ℓ hu'
      have hres := shear_resid hp1 k ℓ a lam hu'
      have h1 : ∀ᵐ z ∂volume.restrict (neumannCyl k T),
          modelOp (shearCoeff k ℓ a) (hessComp (shearMat k ℓ 1) uxx') (linX (shearMat k ℓ (-1)) z) +
              ut' (linX (shearMat k ℓ 1) (linX (shearMat k ℓ (-1)) z)) -
              (lam : ℂ) * u' (linX (shearMat k ℓ 1) (linX (shearMat k ℓ (-1)) z)) = f z := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T) hres, hf']
          with z h1 h2
        rw [← h1, h2]
      have h2 := ae_comp_linX hSiS hSSi dSi (neumannCyl k T) h1
      rw [pQSi] at h2
      have h3 := hwuniq _ _ _ _ hw' (hEven u' he') (by
        filter_upwards [h2] with y hy
        simp only [linX_shear_shear_inv] at hy
        exact hy)
      have h4 := ae_comp_linX hSSi hSiS dS (neumannCyl k T) h3
      rw [pQS] at h4
      filter_upwards [h4] with z hz
      simp only [linX_shear_inv_shear] at hz
      exact hz
  · -- the estimate
    obtain ⟨hw, -⟩ := shear_transfer hp1 k ℓ hu
    have hrel := (shear_transfer hp1 k ℓ hu).2
    set wxx := hessComp (shearMat k ℓ 1) uxx with hwxx
    have est := hNeu.2 _ _ _ _ hw (hEven u he)
    set c := shearConst k ℓ with hc
    have hc0 : 0 ≤ c := shearConst_nonneg k ℓ
    have n1 : eLpNorm (fun z => ut (linX (shearMat k ℓ 1) z)) p (volume.restrict (neumannCyl k T)) =
        eLpNorm ut p (volume.restrict (neumannCyl k T)) := by
      rw [← eLpNorm_comp_linX hSiS hSSi dSi (neumannCyl k T) ut p, pQSi]
    have n3 : eLpNorm (fun z => u (linX (shearMat k ℓ 1) z)) p (volume.restrict (neumannCyl k T)) =
        eLpNorm u p (volume.restrict (neumannCyl k T)) := by
      rw [← eLpNorm_comp_linX hSiS hSSi dSi (neumannCyl k T) u p, pQSi]
    have n2 : eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) ≤
        ENNReal.ofReal c * eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k T)) := by
      have hb : ∀ᵐ z ∂volume.restrict (neumannCyl k T),
          ‖hessNorm uxx z‖ ≤ ‖(c • fun y => hessNorm wxx (linX (shearMat k ℓ (-1)) y)) z‖ := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T)
          (ae_all_iff.2 fun i => ae_all_iff.2 fun j => hrel i j)] with z hz
        have hz' : hessNorm uxx z = hessNorm (hessComp (shearMat k ℓ (-1)) wxx) z := by
          unfold hessNorm; simp only [hz]
        have h0 : 0 ≤ hessNorm uxx z := Real.sqrt_nonneg _
        have h1 : 0 ≤ c * hessNorm wxx (linX (shearMat k ℓ (-1)) z) :=
          mul_nonneg hc0 (Real.sqrt_nonneg _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg h0, Pi.smul_apply, smul_eq_mul,
          abs_of_nonneg h1, hz']
        exact hessNorm_hessComp_le (shearMat k ℓ (-1)) wxx z
      have hm : AEStronglyMeasurable (hessNorm uxx) (volume.restrict (neumannCyl k T)) :=
        aestronglyMeasurable_hessNorm' fun i j =>
          (hu.2.2.2.1 i j).aestronglyMeasurable.mono_measure hQH
      refine (eLpNorm_mono_ae hm hb).trans (le_of_eq ?_)
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hc0]
      congr 1
      rw [← eLpNorm_comp_linX hSSi hSiS dS (neumannCyl k T) (hessNorm wxx) p, pQS]
    have n4 : eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k T)) =
        eLpNorm (fun z => modelOp (shearCoeff k ℓ a) wxx z + ut (linX (shearMat k ℓ 1) z) -
          (lam : ℂ) * u (linX (shearMat k ℓ 1) z)) p (volume.restrict (neumannCyl k T)) := by
      rw [eLpNorm_congr_ae (ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T)
        (shear_resid hp1 k ℓ a lam hu))]
      have h := eLpNorm_comp_linX hSSi hSiS dS (neumannCyl k T) (p := p)
        (fun y => modelOp (shearCoeff k ℓ a) wxx y + ut (linX (shearMat k ℓ 1) y) -
          (lam : ℂ) * u (linX (shearMat k ℓ 1) y))
      rw [pQS] at h
      exact h
    set A := eLpNorm (fun z => ut (linX (shearMat k ℓ 1) z)) p (volume.restrict (neumannCyl k T))
    set B := eLpNorm (hessNorm wxx) p (volume.restrict (neumannCyl k T))
    set E := ENNReal.ofReal lam * eLpNorm (fun z => u (linX (shearMat k ℓ 1) z)) p
      (volume.restrict (neumannCyl k T))
    calc eLpNorm ut p (volume.restrict (neumannCyl k T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T))
        ≤ A + ENNReal.ofReal c * B + E := by
          rw [← n1, ← n3]; gcongr
      _ = (A + E) + ENNReal.ofReal c * B := by ring
      _ ≤ (A + B + E) + ENNReal.ofReal c * (A + B + E) := by
          refine add_le_add (add_le_add le_self_add le_rfl) ?_
          gcongr
          exact le_add_self.trans le_self_add
      _ = (1 + ENNReal.ofReal c) * (A + B + E) := by ring
      _ ≤ (1 + ENNReal.ofReal c) * ((N : ℝ≥0∞) * eLpNorm (fun z =>
            modelOp (shearCoeff k ℓ a) wxx z + ut (linX (shearMat k ℓ 1) z) -
              (lam : ℂ) * u (linX (shearMat k ℓ 1) z)) p
            (volume.restrict (neumannCyl k T))) := by gcongr
      _ = _ := by
          rw [← n4, ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one,
            show ((c.toNNReal : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal c from rfl]
          ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
