/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.ExtProdLip
public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.StraightenTime
public import Mathlib.Analysis.Normed.Operator.Prod

/-!
# The boundary-straightening map: spatial and time derivatives

The boundary-straightening map, in the form needed by the time-dependent change of variables.
Write `Φ(t, X) = X + x¹ EV(t, X)` (`straighten`) as
`Φ(t, X) = X + (F_{V¹}(t, X), (F_{V′_j}(t, X))_j)` with `F_m(t, r, y) = r E_ψ m(t, |r|, y)`
(`extProd`, `straighten_eq_extProd`). Then, for `θ > 0` (and `θ ≥ ½`, a `C²` kernel where
stated):
* `hasFDerivAt_straighten`: `D_XΦ(t, X) = straightenD t X` at **every** `X` (also on `x¹ = 0`);
* `continuous_straightenD`: `(t, X) ↦ D_XΦ(t, X)` is continuous;
* `straightenD_boundary`: on `x¹ = 0`, `D_XΦ(t, 0, y) = I + V(t, y) e₁ᵀ`;
* `exists_lip_straightenD`: `D_XΦ(t, ·)` is Lipschitz on `{|x¹| ≤ 1}`, uniformly in `t`;
* `norm_straightenD_boundary_sub_le`: `‖D_XΦ(t, 0, y) − D_XΦ(t′, 0, y)‖ ≤ C_V H |t − t′|^θ`;
* `hasDerivAt_straighten_time_all`: `∂_tΦ(t, X) = straightenT t X` at every `(t, X)`
  (it is `0` on `x¹ = 0`), `measurable_straightenT`, `norm_straightenT_le`.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008, §8.3 (domains of class `C^k`; flattening of the
  boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set ContinuousLinearMap

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m ψ : ℝ × E → ℝ}

/-- The spatial part of `DF_m`: `(a, k) ↦ DF_m(t, r, y)(0, a, k)`. -/
noncomputable def extProdDX (ψ m : ℝ × E → ℝ) (v : ℝ × ℝ × E) : (ℝ × E) →L[ℝ] ℝ :=
  (extProdDeriv ψ m v).comp ((0 : (ℝ × E) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ (ℝ × E)))

omit [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure] in
theorem extProdDX_apply (v : ℝ × ℝ × E) (w : ℝ × E) :
    extProdDX ψ m v w = extProdCr ψ m v * w.1 + extProdCy ψ m v w.2 := by
  simp [extProdDX, extProdDeriv, smul_eq_mul, mul_comm]

theorem hasFDerivAt_extProd_space (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t : ℝ)
    (X : ℝ × E) :
    HasFDerivAt (fun X : ℝ × E => extProd ψ m (t, X)) (extProdDX ψ m (t, X)) X :=
  (hasFDerivAt_extProd hm hθ hψ hψc hψ1 (t, X)).comp X
    ((hasFDerivAt_const t X).prodMk (hasFDerivAt_id X))

theorem continuous_extProdDX (hm : IsBoundaryCoeff θ K L H m) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) : Continuous (extProdDX ψ m) := by
  refine continuous_clm_apply.2 fun w => ?_
  simp only [extProdDX_apply]
  exact ((continuous_extProdCr hm hθ hψ hψc).mul continuous_const).add
    ((continuous_extProdCy hm hθ hL hψ hψc).clm_apply continuous_const)

/-- For each direction `w`, `X ↦ DF_m(t, X) w` is Lipschitz on `{|x¹| ≤ 1}`, uniformly
in `t`. -/
theorem exists_lip_extProdDX_apply (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ)
    (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (w : ℝ × E) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (X X' : ℝ × E), |X.1| ≤ 1 → |X'.1| ≤ 1 →
      |extProdDX ψ m (t, X) w - extProdDX ψ m (t, X') w| ≤ C * ‖X - X'‖ := by
  set A := scaleLipConst ψ θ L H + scaleLipConst (scaleKernel ψ) θ L H
  set B := L * (∫ q : ℝ × E, |ψ q|) + L * ∫ q : ℝ × E, |scaleKernel ψ q|
  set A' := scaleLipConst (spaceKernel ψ w.2) θ L H
  set B' := L * ∫ q : ℝ × E, |spaceKernel ψ w.2 q|
  have hA : 0 ≤ A := add_nonneg (scaleLipConst_nonneg _ hH hL) (scaleLipConst_nonneg _ hH hL)
  have hB : 0 ≤ B := add_nonneg (yLipConst_nonneg _ hL) (yLipConst_nonneg _ hL)
  have hA' : 0 ≤ A' := scaleLipConst_nonneg _ hH hL
  have hB' : 0 ≤ B' := yLipConst_nonneg _ hL
  refine ⟨(A + B) * |w.1| + (A' + B'), by positivity, fun t X X' hX hX' => ?_⟩
  have hr : |X.1 - X'.1| ≤ ‖X - X'‖ := by
    have := norm_fst_le (X - X'); rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  have hy : ‖X.2 - X'.2‖ ≤ ‖X - X'‖ := by
    have := norm_snd_le (X - X'); rwa [Prod.snd_sub] at this
  have h1 := abs_extProdCr_sub_le hm hθ hH hL hψ hψc t hX hX' X.2 X'.2
  have h2 := abs_extProdCy_apply_sub_le hm hθ hH hL hψ hψc t w.2 hX hX' X.2 X'.2
  rw [extProdDX_apply, extProdDX_apply]
  have hN : 0 ≤ ‖X - X'‖ := norm_nonneg _
  have e1 : |extProdCr ψ m (t, X) - extProdCr ψ m (t, X')| ≤ (A + B) * ‖X - X'‖ :=
    h1.trans (by nlinarith [mul_le_mul_of_nonneg_left hr hA, mul_le_mul_of_nonneg_left hy hB])
  have e2 : |extProdCy ψ m (t, X) w.2 - extProdCy ψ m (t, X') w.2| ≤ (A' + B') * ‖X - X'‖ :=
    h2.trans (by nlinarith [mul_le_mul_of_nonneg_left hr hA', mul_le_mul_of_nonneg_left hy hB'])
  calc |extProdCr ψ m (t, X) * w.1 + extProdCy ψ m (t, X) w.2 -
        (extProdCr ψ m (t, X') * w.1 + extProdCy ψ m (t, X') w.2)|
      = |(extProdCr ψ m (t, X) - extProdCr ψ m (t, X')) * w.1 +
          (extProdCy ψ m (t, X) w.2 - extProdCy ψ m (t, X') w.2)| := by ring_nf
    _ ≤ |extProdCr ψ m (t, X) - extProdCr ψ m (t, X')| * |w.1| +
          |extProdCy ψ m (t, X) w.2 - extProdCy ψ m (t, X') w.2| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ (A + B) * ‖X - X'‖ * |w.1| + (A' + B') * ‖X - X'‖ :=
        add_le_add (mul_le_mul_of_nonneg_right e1 (abs_nonneg _)) e2
    _ = _ := by ring

end General

variable {n : ℕ}

variable {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- `toEuc` as a continuous linear map. -/
noncomputable abbrev toEucL (n : ℕ) : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))

theorem toEucL_apply (f : Fin n → ℝ) : toEucL n f = toEuc f := rfl

/-- `Φ(t, X) = X + (F_{V¹}(t, X), (F_{V′_j}(t, X))_j)`. -/
theorem straighten_eq_extProd (t : ℝ) (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    straighten ψ V1 V' t X =
      X + (extProd ψ V1 (t, X), toEuc fun j => extProd ψ (V' j) (t, X)) := by
  refine Prod.ext ?_ ?_
  · simp [straighten, extCoeff, extProd]
  · simp only [straighten, extCoeff, extProd, Prod.snd_add, Prod.smul_snd, toEuc, ← map_smul]
    rfl

/-- The spatial derivative `D_XΦ(t, X)`. -/
noncomputable def straightenD (ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ _ + (extProdDX ψ V1 (t, X)).prod
    ((toEucL n).comp (ContinuousLinearMap.pi fun j => extProdDX ψ (V' j) (t, X)))

theorem straightenD_apply (t : ℝ) (X w : ℝ × EuclideanSpace ℝ (Fin n)) :
    straightenD ψ V1 V' t X w =
      w + (extProdDX ψ V1 (t, X) w, toEuc fun j => extProdDX ψ (V' j) (t, X) w) := rfl

/-- `D_XΦ(t, X) = straightenD t X` at every `X`. -/
theorem hasFDerivAt_straighten {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t : ℝ)
    (X : ℝ × EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (straighten ψ V1 V' t) (straightenD ψ V1 V' t X) X := by
  have h1 := hasFDerivAt_extProd_space hV hθ hψ hψc hψ1 t X
  have h2 : HasFDerivAt (fun X => fun j => extProd ψ (V' j) (t, X))
      (ContinuousLinearMap.pi fun j => extProdDX ψ (V' j) (t, X)) X :=
    hasFDerivAt_pi.2 fun j => hasFDerivAt_extProd_space (hV' j) hθ hψ hψc hψ1 t X
  have h3 := (toEucL n).hasFDerivAt.comp X h2
  have h4 := (hasFDerivAt_id X).add (h1.prodMk h3)
  refine h4.congr_of_eventuallyEq (Eventually.of_forall fun Y => ?_)
  rw [straighten_eq_extProd]
  rfl

/-- `(t, X) ↦ D_XΦ(t, X)` is continuous. -/
theorem continuous_straightenD {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    Continuous fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) => straightenD ψ V1 V' z.1 z.2 := by
  refine continuous_clm_apply.2 fun w => ?_
  simp only [straightenD_apply]
  have hc : ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ K L H m →
      Continuous fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) => extProdDX ψ m (z.1, z.2) w :=
    fun hm => ((continuous_extProdDX hm hθ hL hψ hψc).comp
      (continuous_fst.prodMk continuous_snd)).clm_apply continuous_const
  exact continuous_const.add ((hc hV).prodMk
    (continuous_toEuc.comp (continuous_pi fun j => hc (hV' j))))

/-- On the boundary, `D_XΦ(t, 0, y) = I + V(t, y) e₁ᵀ`. -/
theorem straightenD_boundary {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    straightenD ψ V1 V' t (0, y) = boundaryJac (V1 (t, y), toEuc fun j => V' j (t, y)) :=
  (hasFDerivAt_straighten hV hV' hθ hψ hψc hψ1 t (0, y)).unique
    (hasFDerivAt_straighten_boundary hV hV' hθ hψ.continuous hψc hψ1 t y)

theorem norm_boundaryJac_sub_le (v v' : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖boundaryJac v - boundaryJac v'‖ ≤ ‖v - v'‖ := by
  have : boundaryJac v - boundaryJac v' =
      (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin n))).smulRight (v - v') := by
    refine ContinuousLinearMap.ext fun X => ?_
    simp [boundaryJac_apply, smul_sub]
  rw [this, norm_smulRight_apply]
  exact mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ _)

theorem norm_boundaryJac_le (v : ℝ × EuclideanSpace ℝ (Fin n)) :
    ‖boundaryJac v‖ ≤ 1 + ‖v‖ := by
  have h := norm_boundaryJac_sub_le v 0
  have h0 : boundaryJac (0 : ℝ × EuclideanSpace ℝ (Fin n)) = ContinuousLinearMap.id ℝ _ := by
    refine ContinuousLinearMap.ext fun X => ?_; simp [boundaryJac_apply]
  rw [h0, sub_zero] at h
  calc ‖boundaryJac v‖ = ‖(boundaryJac v - ContinuousLinearMap.id ℝ _) +
        ContinuousLinearMap.id ℝ _‖ := by rw [sub_add_cancel]
    _ ≤ ‖v‖ + 1 := (norm_add_le _ _).trans (add_le_add h (norm_id_le))
    _ = 1 + ‖v‖ := add_comm _ _

/-- The boundary Jacobian is Hölder in time:
`‖D_XΦ(t, 0, y) − D_XΦ(t′, 0, y)‖ ≤ (1 + ‖toEuc‖) H |t − t′|^θ`. -/
theorem norm_straightenD_boundary_sub_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t t' : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    ‖straightenD ψ V1 V' t (0, y) - straightenD ψ V1 V' t' (0, y)‖ ≤
      (1 + toEucNorm n) * (H * |t - t'| ^ θ) := by
  rw [straightenD_boundary hV hV' hθ hψ hψc hψ1, straightenD_boundary hV hV' hθ hψ hψc hψ1]
  refine (norm_boundaryJac_sub_le _ _).trans ?_
  have hB : 0 ≤ H * |t - t'| ^ θ := mul_nonneg hH (Real.rpow_nonneg (abs_nonneg _) _)
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    exact (hV.hol t t' y).trans (le_mul_of_one_le_left hB (by linarith))
  · simp only [Prod.snd_sub, toEuc_sub]
    refine (norm_toEuc_le _).trans ?_
    have hf : ‖(fun j => V' j (t, y)) - fun j => V' j (t', y)‖ ≤ H * |t - t'| ^ θ :=
      (pi_norm_le_iff_of_nonneg hB).2 fun j => by
        rw [Pi.sub_apply, Real.norm_eq_abs]; exact (hV' j).hol t t' y
    calc toEucNorm n * _ ≤ toEucNorm n * (H * |t - t'| ^ θ) := mul_le_mul_of_nonneg_left hf hT
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hB

/-- `D_XΦ(t, ·)` is Lipschitz on `{|x¹| ≤ 1}`, uniformly in `t` (`θ ≥ ½`, `ψ ∈ C²`). -/
theorem exists_lip_straightenD {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t (X X' : ℝ × EuclideanSpace ℝ (Fin n)), |X.1| ≤ 1 → |X'.1| ≤ 1 →
      ‖straightenD ψ V1 V' t X - straightenD ψ V1 V' t X'‖ ≤ C * ‖X - X'‖ := by
  set b := Module.finBasis ℝ (ℝ × EuclideanSpace ℝ (Fin n))
  obtain ⟨Cb, hCb, hb⟩ := b.exists_opNorm_le (F := ℝ × EuclideanSpace ℝ (Fin n))
  choose C1 hC1 h1 using fun i => exists_lip_extProdDX_apply hV hθ hH hL hψ hψc (b i)
  choose C2 hC2 h2 using fun i j => exists_lip_extProdDX_apply (hV' j) hθ hH hL hψ hψc (b i)
  set Ci : _ → ℝ := fun i => C1 i + toEucNorm n * ∑ j, C2 i j
  have hCi : ∀ i, 0 ≤ Ci i := fun i =>
    add_nonneg (hC1 i) (mul_nonneg (norm_nonneg _) (Finset.sum_nonneg fun j _ => hC2 i j))
  refine ⟨Cb * ∑ i, Ci i, mul_nonneg hCb.le (Finset.sum_nonneg fun i _ => hCi i),
    fun t X X' hX hX' => ?_⟩
  have hN : 0 ≤ ‖X - X'‖ := norm_nonneg _
  have hS : 0 ≤ (∑ i, Ci i) * ‖X - X'‖ :=
    mul_nonneg (Finset.sum_nonneg fun i _ => hCi i) hN
  rw [mul_assoc]
  refine hb hS fun i => ?_
  have hle : Ci i ≤ ∑ i, Ci i :=
    Finset.single_le_sum (f := Ci) (fun i _ => hCi i) (Finset.mem_univ i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle hN)
  rw [sub_apply, straightenD_apply, straightenD_apply, add_sub_add_left_eq_sub]
  rw [Prod.norm_def]
  refine max_le ?_ ?_
  · simp only [Prod.fst_sub, Real.norm_eq_abs]
    refine (h1 i t X X' hX hX').trans (mul_le_mul_of_nonneg_right ?_ hN)
    exact le_add_of_nonneg_right (mul_nonneg (norm_nonneg _)
      (Finset.sum_nonneg fun j _ => hC2 i j))
  · simp only [Prod.snd_sub, toEuc_sub]
    refine (norm_toEuc_le _).trans ?_
    have hf : ‖(fun j => extProdDX ψ (V' j) (t, X) (b i)) -
        fun j => extProdDX ψ (V' j) (t, X') (b i)‖ ≤ (∑ j, C2 i j) * ‖X - X'‖ := by
      refine (pi_norm_le_iff_of_nonneg
        (mul_nonneg (Finset.sum_nonneg fun j _ => hC2 i j) hN)).2 fun j => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      refine (h2 i j t X X' hX hX').trans (mul_le_mul_of_nonneg_right ?_ hN)
      exact Finset.single_le_sum (f := fun j => C2 i j) (fun j _ => hC2 i j)
        (Finset.mem_univ j)
    calc toEucNorm n * _ ≤ toEucNorm n * ((∑ j, C2 i j) * ‖X - X'‖) :=
          mul_le_mul_of_nonneg_left hf (norm_nonneg _)
      _ ≤ Ci i * ‖X - X'‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC1 i)) hN

/-- The time derivative `∂_tΦ(t, X) = x¹ ∂_t EV(t, X)` (it vanishes on `x¹ = 0`). -/
noncomputable def straightenT (ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ)
    (V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ)
    (X : ℝ × EuclideanSpace ℝ (Fin n)) : ℝ × EuclideanSpace ℝ (Fin n) :=
  X.1 • extCoeffTime ψ V1 V' t X

/-- `∂_tΦ(t, X) = straightenT t X` at every `(t, X)`. -/
theorem hasDerivAt_straighten_time_all {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (X : ℝ × EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun t' => straighten ψ V1 V' t' X) (straightenT ψ V1 V' t X) t := by
  rcases eq_or_ne X.1 0 with hX | hX
  · have hc : (fun t' => straighten ψ V1 V' t' X) = fun _ => X := by
      funext t'; simp [straighten, hX]
    rw [hc, straightenT, hX, zero_smul]
    exact hasDerivAt_const t X
  · exact hasDerivAt_straighten_time hV hV' hθ hψ hψc hX t

theorem straightenTimeLip_nonneg {θ H : ℝ} (hH : 0 ≤ H) : 0 ≤ straightenTimeLip ψ θ H := by
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  exact mul_nonneg (by linarith) (mul_nonneg hH
    (integral_nonneg fun q => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))

theorem norm_straightenT_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) {X : ℝ × EuclideanSpace ℝ (Fin n)}
    (hX1 : |X.1| ≤ 1) (t : ℝ) : ‖straightenT ψ V1 V' t X‖ ≤ straightenTimeLip ψ θ H := by
  rcases eq_or_ne X.1 0 with hX | hX
  · rw [straightenT, hX, zero_smul, norm_zero]; exact straightenTimeLip_nonneg hH
  · exact norm_straighten_timeDeriv_le hV hV' hθ hH hψ hψc hX hX1 t

theorem measurable_straightenT {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 0 < θ) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    Measurable fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) => straightenT ψ V1 V' z.1 z.2 := by
  have hc : ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ K L H m →
      Measurable fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) =>
        (|z.2.1| ^ 2)⁻¹ * scaleMollify (timeKernel ψ) m z.1 |z.2.1| z.2.2 := by
    intro m hm
    have h1 := (continuous_scaleMollify hm hθ (continuous_timeKernel hψ)
      (hasCompactSupport_timeKernel hψc)).comp
      (by fun_prop : Continuous fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) =>
        (z.1, |z.2.1|, z.2.2))
    exact (by fun_prop : Measurable fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) =>
      (|z.2.1| ^ 2)⁻¹).mul h1.measurable
  have hE : Measurable fun z : ℝ × (ℝ × EuclideanSpace ℝ (Fin n)) =>
      extCoeffTime ψ V1 V' z.1 z.2 :=
    (hc hV).prodMk (continuous_toEuc.measurable.comp (measurable_pi_iff.2 fun j => hc (hV' j)))
  exact (measurable_snd.fst).smul hE

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
