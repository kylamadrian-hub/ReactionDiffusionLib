/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceTrace.TraceUniq
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateConst

/-!
# Uniqueness for the half-space model in trace form (general constant coefficients)

Let `Q_T = {t > T, x_k > 0}` (`neumannCyl k T`),
`1 < p < ∞`, `λ > 0`, and let `A` be a constant Chapter 4 coefficient. If `z ∈ W^{1,2}_p(Q_T)`
solves `z_t + A^{ij} D_{ij} z − λz = 0` a.e. in `Q_T` and `D_k z ∈ W̊^{0,1}_p(Q_T)`, then `z = 0`
a.e. in `Q_T` (`ae_eq_zero_of_trace`).

Proof. Let `S` be the conormal shear (`shearMat k (A e_k) (−1)`, `det S = 1`, `(Sx)^k = x^k`) and
`Ã = S A Sᵀ` (`conormalCoeff k A`), which is block-diagonal. With `Y` the extension by zero of
`D_k z`, the function `Yt = Y ∘ S⁻¹` satisfies the hypotheses of the weak uniqueness theorem for
`Ã`: the weak equation because `(L_Ã^* ψ) ∘ S = L_A^*(ψ ∘ S)` (`adjOp_comp_linX`) and `S`
preserves Lebesgue measure and `Q_T`; the averaged boundary condition because `S` preserves
`x^k`, so the strips for `Yt` and a compact `K` are the strips for `Y` and the compact `S⁻¹K`.
Hence `Yt = 0`, so `D_k z = 0`, and the ray lemma gives `z = 0`. No change of variables in
`W^{1,2}_p` is needed.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Chapter 4).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique
open scoped ENNReal ContDiff

variable {n : ℕ}

/-! ### Test functions composed with a linear change of the space variables -/

/-- `linX M` as a continuous linear map. -/
noncomputable def linXL (M : Matrix (Fin n) (Fin n) ℝ) : ℝ × (Fin n → ℝ) →L[ℝ] ℝ × (Fin n → ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap (LinearMap.toContinuousLinearMap (Matrix.toLin' M))

theorem linXL_apply (M : Matrix (Fin n) (Fin n) ℝ) (z : ℝ × (Fin n → ℝ)) :
    linXL M z = linX M z := by
  change (z.1, Matrix.toLin' M z.2) = (z.1, M.mulVec z.2)
  rw [Matrix.toLin'_apply]

theorem fderiv_comp_linX {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (M : Matrix (Fin n) (Fin n) ℝ) (z v : ℝ × (Fin n → ℝ)) :
    fderiv ℝ (fun w => ψ (linX M w)) z v = fderiv ℝ ψ (linX M z) (linX M v) := by
  have h : HasFDerivAt (fun w => ψ (linXL M w)) ((fderiv ℝ ψ (linXL M z)).comp (linXL M)) z :=
    (hψ (linXL M z)).hasFDerivAt.comp z (linXL M).hasFDerivAt
  simp only [linXL_apply] at h
  rw [h.fderiv]
  simp [linXL_apply]

theorem linX_dirT (M : Matrix (Fin n) (Fin n) ℝ) : linX M (dirT : ℝ × (Fin n → ℝ)) = dirT := by
  simp [linX, dirT]

theorem linX_dirX (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    linX M (dirX i) = ∑ j, M j i • (dirX j : ℝ × (Fin n → ℝ)) := by
  ext l
  · simp [linX, dirX, Prod.fst_sum]
  · simp [linX, dirX, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

theorem dT_comp_linX {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (M : Matrix (Fin n) (Fin n) ℝ) (z : ℝ × (Fin n → ℝ)) :
    dT (fun w => ψ (linX M w)) z = dT ψ (linX M z) := by
  simp only [dT, fderiv_comp_linX hψ M, linX_dirT]

theorem dX_comp_linX {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : Differentiable ℝ ψ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    dX (fun w => ψ (linX M w)) i = fun w => ∑ j, M j i * dX ψ j (linX M w) := by
  funext w
  simp only [dX, fderiv_comp_linX hψ M, linX_dirX, map_sum, map_smul, smul_eq_mul]

theorem dXX_comp_linX {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i i' : Fin n) (z : ℝ × (Fin n → ℝ)) :
    dXX (fun w => ψ (linX M w)) i i' z =
      ∑ j, ∑ m, M j i * M m i' * dXX ψ j m (linX M z) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hdx : ∀ j, Differentiable ℝ fun w => dX ψ j (linX M w) := fun j => by
    have := (differentiable_dX hψ j).comp (linXL M).differentiable
    simpa [Function.comp_def, linXL_apply] using this
  simp only [dXX, dX_comp_linX hd M i]
  rw [fderiv_fun_sum fun j _ => ((hdx j).const_mul (M j i)) z]
  simp only [FunLike.coe_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [fderiv_const_mul ((hdx j) z)]
  simp only [smul_apply, smul_eq_mul]
  rw [fderiv_comp_linX (differentiable_dX hψ j) M, linX_dirX, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [map_smul, smul_eq_mul]
  ring

/-- The conjugated matrix `(M A Mᵀ)_{jm} = Σ_{i,i'} M_{ji} A_{ii'} M_{mi'}`. -/
noncomputable def conjMat (M A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j m => ∑ i, ∑ i', M j i * A i i' * M m i'

/-- **`L*` under a linear change of the space variables**:
`L_A^*(ψ ∘ Φ_M) = (L_{MAMᵀ}^* ψ) ∘ Φ_M`. -/
theorem adjOp_comp_linX (A M : Matrix (Fin n) (Fin n) ℝ) (lam : ℝ)
    {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (z : ℝ × (Fin n → ℝ)) :
    adjOp A lam (fun w => ψ (linX M w)) z = adjOp (conjMat M A) lam ψ (linX M z) := by
  have hd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  simp only [adjOp, dT_comp_linX hd M, dXX_comp_linX hψ M, conjMat, Matrix.of_apply]
  congr 2
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc ∑ i, ∑ i', ∑ j, ∑ m, A i i' * (M j i * M m i' * dXX ψ j m (linX M z))
      = ∑ i, ∑ j, ∑ i', ∑ m, A i i' * (M j i * M m i' * dXX ψ j m (linX M z)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ m, ∑ i', A i i' * (M j i * M m i' * dXX ψ j m (linX M z)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ j, ∑ i, ∑ m, ∑ i', A i i' * (M j i * M m i' * dXX ψ j m (linX M z)) :=
        Finset.sum_comm
    _ = ∑ j, ∑ m, ∑ i, ∑ i', A i i' * (M j i * M m i' * dXX ψ j m (linX M z)) :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
        ring

theorem isTestR_comp_linX {ψ : ℝ × (Fin n → ℝ) → ℝ} (hψ : IsTestR ψ)
    {M N : Matrix (Fin n) (Fin n) ℝ} (hMN : M * N = 1) (hNM : N * M = 1) :
    IsTestR fun w => ψ (linX M w) := by
  refine ⟨?_, ?_⟩
  · have := hψ.1.comp (linXL M).contDiff
    simpa [Function.comp_def, linXL_apply] using this
  · exact hψ.2.comp_homeomorph (linXHomeo M N hMN hNM)

theorem tsupport_comp_linX (ψ : ℝ × (Fin n → ℝ) → ℝ) {M N : Matrix (Fin n) (Fin n) ℝ}
    (hMN : M * N = 1) (hNM : N * M = 1) :
    tsupport (fun w => ψ (linX M w)) = linX M ⁻¹' tsupport ψ :=
  tsupport_comp_eq_preimage ψ (linXHomeo M N hMN hNM)

/-! ### The conormal shear -/

theorem preimage_shear_halfCyl (k : Fin n) (ℓ : Fin n → ℝ) (s : ℝ) :
    linX (shearMat k ℓ s) ⁻¹' {x : ℝ × (Fin n → ℝ) | 0 < x.2 k} = {x | 0 < x.2 k} := by
  ext z
  simp [linX, shearMat_mulVec_self]

theorem conormalCoeff_eq_conjMat (k : Fin n) (A : Matrix (Fin n) (Fin n) ℝ) :
    conormalCoeff k A = conjMat (shearMat k (fun i => A i k) (-1)) A := rfl

/-- **Uniqueness in trace form**, general constant Chapter 4 coefficient. -/
theorem ae_eq_zero_of_trace {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ⊤) (k : Fin (n + 1)) {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA4 : IsCh4Coeff κ fun _ : ℝ => A) {lam : ℝ} (hlam : 0 < lam) (T : WithBot ℝ)
    {z zt : ℝ × (Fin (n + 1) → ℝ) → ℂ} {zx : Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    {zxx : Fin (n + 1) → Fin (n + 1) → ℝ × (Fin (n + 1) → ℝ) → ℂ}
    (hz : IsW12pSobolev p (neumannCyl k T) z zt zx zxx)
    (hL : ∀ᵐ x ∂volume.restrict (neumannCyl k T),
      modelOp (fun _ => A) zxx x + zt x - (lam : ℂ) * z x = 0)
    (hB : IsW01pZero p (neumannCyl k T) (zx k)) :
    z =ᵐ[volume.restrict (neumannCyl k T)] 0 := by
  set ℓ : Fin (n + 1) → ℝ := fun i => A i k
  set S := shearMat k ℓ (-1)
  set Si := shearMat k ℓ 1
  have hSSi : S * Si = 1 := shearMat_neg_mul k ℓ 1
  have hSiS : Si * S = 1 := shearMat_mul_neg k ℓ 1
  have hdS : |S.det| = 1 := abs_det_shearMat k ℓ (-1)
  have hdSi : |Si.det| = 1 := abs_det_shearMat k ℓ 1
  set H := neumannCyl k T
  set Q : Set (ℝ × (Fin (n + 1) → ℝ)) := {x | 0 < x.2 k}
  have hkk : A k k ≠ 0 := (hκ.1.trans_le (coeff_kk_le hA4 k 0).1).ne'
  have hsym : ∀ i j, A i j = A j i := fun i j => hA4.2.1 0 i j
  set Ã := conormalCoeff k A
  have hÃ4 : IsCh4Coeff (κ / shearEllK k ℓ) (fun _ => Ã) := isCh4Coeff_shearCoeff hκ.1 hA4 k ℓ
  have hκ' := shearCoeff_kappa_lt_one hκ k ℓ
  have hÃ : ∀ j, j ≠ k → Ã k j = 0 ∧ Ã j k = 0 := fun j hj =>
    ⟨conormalCoeff_row hsym hkk hj, (hÃ4.2.1 0 j k).trans (conormalCoeff_row hsym hkk hj)⟩
  set Y := H.indicator (zx k)
  set Yt : ℝ × (Fin (n + 1) → ℝ) → ℂ := fun y => Y (linX Si y)
  have hlinSSi : ∀ y, linX S (linX Si y) = y := fun y => by
    rw [linX_linX, hSSi]; simp [linX]
  have hlinSiS : ∀ x, linX Si (linX S x) = x := fun x => by
    rw [linX_linX, hSiS]; simp [linX]
  have hmp := measurePreserving_linX hdSi
  have hme := measurableEmbedding_linX hSiS hSSi
  have hYQ : MemLp Y p (volume.restrict Q) := memLp_indicator_halfCyl hB.1
  have hYtQ : MemLp Yt p (volume.restrict Q) := by
    have := (memLp_comp_linX_iff hSiS hSSi hdSi Q (g := Y) (p := p)).2 hYQ
    rwa [preimage_shear_halfCyl] at this
  -- the weak equation for `Yt`
  have hweak : ∀ ψ : ℝ × (Fin (n + 1) → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ Q →
      tsupport ψ ⊆ halfSpace (n + 1) T → ∫ x in Q, Yt x * (adjOp Ã lam ψ x : ℂ) = 0 := by
    intro ψ hψ hψQ hψT
    have hψ' := isTestR_comp_linX hψ hSSi hSiS
    have hts := tsupport_comp_linX ψ hSSi hSiS
    have h0 := integral_indicator_ux_mul_adjOp hp.le hz hL k _ hψ'
      (by rw [hts, ← preimage_shear_halfCyl k ℓ (-1)]; exact preimage_mono hψQ)
      (by rw [hts, ← preimage_shear_halfSpace k ℓ (-1) T]; exact preimage_mono hψT)
    have e1 : ∀ y, Yt y * (adjOp Ã lam ψ y : ℂ) =
        (fun x => Y x * (adjOp Ã lam ψ (linX S x) : ℂ)) (linX Si y) := fun y => by
      simp only [Yt, hlinSSi]
    simp_rw [e1]
    have h2 := hmp.setIntegral_preimage_emb hme
      (fun x => Y x * (adjOp Ã lam ψ (linX S x) : ℂ)) Q
    rw [preimage_shear_halfCyl] at h2
    rw [h2, ← h0]
    refine setIntegral_congr_fun (measurableSet_lt measurable_const
      ((measurable_pi_apply k).comp measurable_snd)) fun x _ => ?_
    rw [adjOp_comp_linX A S lam hψ.1 x]
    rfl
  -- the averaged boundary condition for `Yt`
  have hstrip : ∀ K : Set (ℝ × (Fin (n + 1) → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖Yt x‖)
        (𝓝[>] 0) (𝓝 0) := by
    intro K hK
    have hK' : IsCompact (linX S ⁻¹' K) :=
      (linXHomeo S Si hSSi hSiS).isCompact_preimage.2 hK
    refine (tendsto_strip_indicator_of_isW01pZero hp.le hB _ hK').congr fun δ => ?_
    congr 1
    have h2 := hmp.setIntegral_preimage_emb hme (fun x => ‖Y x‖)
      (Q ∩ (linX S ⁻¹' K ∩ {x | x.2 k ≤ 2 * δ}))
    have hpre : linX Si ⁻¹' (Q ∩ (linX S ⁻¹' K ∩ {x | x.2 k ≤ 2 * δ})) =
        Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}) := by
      ext y
      simp only [mem_preimage, mem_inter_iff, hlinSSi, Q, mem_ofPred_eq]
      simp [linX, Si, shearMat_mulVec_self]
    rw [hpre] at h2
    exact h2.symm
  have hYt0 := ae_eq_zero_of_weak_strip_neumannCyl hκ' hp hp' hÃ4 hÃ hlam hYtQ hweak hstrip
  -- back to `D_k z`
  have hY0 : ∀ᵐ x ∂volume.restrict H, Y x = 0 := by
    have := ae_comp_linX hSSi hSiS hdS H hYt0
    rw [preimage_shear_neumannCyl] at this
    filter_upwards [this] with x hx
    simpa [Yt, hlinSiS] using hx
  have hzx : zx k =ᵐ[volume.restrict H] 0 := by
    filter_upwards [hY0, ae_restrict_mem (measurableSet_neumannCyl k T)] with x hx hxH
    simpa [Y, hxH] using hx
  exact IsW12pSobolev.ae_eq_zero_of_dK hp.le hp'.ne hz hzx

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceTrace

end
