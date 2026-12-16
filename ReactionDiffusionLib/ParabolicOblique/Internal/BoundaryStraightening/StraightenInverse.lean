/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.BoundaryStraightening.StraightenMap
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The straightening map: local bi-Lipschitz inverse (Lemma S, (S4))

Boundary-straightening argument, Lemma S. For `θ ≥ ½` the boundary-scale mollifier is Lipschitz in
the scale on `[0, 1]`: `|E_φ m(t, b, y) − E_φ m(t, a, y)| ≤ (H M + L M′)(b − a)`
(`abs_scaleMollify_sub_scale_le`; mean value theorem with `|∂_ρ E| ≤ H ρ^{2θ−1} M + L M′`), so
`EV` is Lipschitz near the boundary (`norm_extCoeff_sub_le`). Writing
`Φ(X) − Φ(X′) − A₀(X − X′) = (x¹ − x′¹)(EV(X) − EV(X₀)) + x′¹ (EV(X) − EV(X′))`,
`A₀ = I + EV(X₀) e₁ᵀ`, `X₀ = (0, y₀)`, the map `Φ(t, ·)` approximates `A₀` on the ball of
radius `r` about `X₀` within `2 C r` (`approximatesLinearOn_straighten`). `A₀` is invertible
when `1 + V¹ ≠ 0` (`boundaryJacEquiv`), and Mathlib's Lipschitz inverse function theorem gives
a homeomorphism of a small ball onto an open set, with Lipschitz inverse
(`exists_straighten_openPartialHomeomorph`).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening

open MeasureTheory Filter Topology Set Metric
open scoped NNReal

section Scale

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [FiniteDimensional ℝ E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]

variable {θ K L H : ℝ} {m φ : ℝ × E → ℝ}

/-- For `θ ≥ ½`, `E_φ m` is Lipschitz in the scale on `[0, 1]`. -/
theorem abs_scaleMollify_sub_scale_le (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ)
    (hH : 0 ≤ H) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (t : ℝ) (y : E) :
    |scaleMollify φ m t b y - scaleMollify φ m t a y| ≤
      (H * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|) * (b - a) := by
  have hθ0 : 0 < θ := by linarith
  set M := ∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|
  set M' := ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|
  have hM : 0 ≤ M :=
    integral_nonneg fun q => mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)
  rcases hab.eq_or_lt with rfl | hab'
  · simp
  have hcont : ContinuousOn (fun ρ => scaleMollify φ m t ρ y) (Icc a b) :=
    ((continuous_scaleMollify hm hθ0 hφ.continuous hφc).comp
      (by fun_prop : Continuous fun ρ : ℝ => (t, ρ, y))).continuousOn
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope
    (fun ρ => scaleMollify φ m t ρ y) (fun ρ => ρ⁻¹ * scaleMollify (scaleKernel φ) m t ρ y)
    hab' hcont fun ρ hρ =>
      hasDerivAt_scaleMollify_scale hm hθ0 hφ hφc (ha.trans_lt hρ.1) t y
  have hc0 : 0 < c := ha.trans_lt hc.1
  have hbd := abs_scaleDeriv_scaleMollify_le hm hθ0 hφ hφc hc0 t y
  have hpow : c ^ (2 * θ - 1) ≤ 1 := Real.rpow_le_one hc0.le (hc.2.le.trans hb) (by linarith)
  have hderiv : |c⁻¹ * scaleMollify (scaleKernel φ) m t c y| ≤ H * M + L * M' :=
    hbd.trans (by
      have : H * c ^ (2 * θ - 1) * M ≤ H * M := by
        rw [mul_assoc, mul_comm (c ^ _), ← mul_assoc]
        exact mul_le_of_le_one_right (mul_nonneg hH hM) hpow
      linarith)
  have hba : 0 < b - a := sub_pos.2 hab'
  rw [eq_div_iff hba.ne'] at hslope
  rw [← hslope, abs_mul, abs_of_pos hba]
  exact mul_le_mul_of_nonneg_right hderiv hba.le

/-- Lipschitz bound in `(ρ, y)` on `[0, 1] × E`. -/
theorem abs_scaleMollify_sub_le_lip (hm : IsBoundaryCoeff θ K L H m) (hθ : 1 / 2 ≤ θ)
    (hH : 0 ≤ H) (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) {ρ ρ' : ℝ}
    (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hρ' : 0 ≤ ρ') (hρ'1 : ρ' ≤ 1) (t : ℝ) (y y' : E) :
    |scaleMollify φ m t ρ y - scaleMollify φ m t ρ' y'| ≤
      (H * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|) * |ρ - ρ'| +
        L * (∫ q : ℝ × E, |φ q|) * ‖y - y'‖ := by
  have hθ0 : 0 < θ := by linarith
  have h1 : |scaleMollify φ m t ρ y - scaleMollify φ m t ρ' y| ≤
      (H * (∫ q : ℝ × E, |q.1| ^ θ * |scaleKernel φ q|) +
        L * ∫ q : ℝ × E, ‖q.2‖ * |scaleKernel φ q|) * |ρ - ρ'| := by
    rcases le_total ρ' ρ with h | h
    · rw [abs_of_nonneg (sub_nonneg.2 h)]
      exact abs_scaleMollify_sub_scale_le hm hθ hH hφ hφc hρ' h hρ1 t y
    · rw [abs_sub_comm, abs_of_nonpos (sub_nonpos.2 h), neg_sub]
      exact abs_scaleMollify_sub_scale_le hm hθ hH hφ hφc hρ h hρ'1 t y
  have h2 := abs_scaleMollify_sub_scaleMollify_space_le hm hθ0 hφ.continuous hφc t ρ' y y'
  calc _ = |(scaleMollify φ m t ρ y - scaleMollify φ m t ρ' y) +
        (scaleMollify φ m t ρ' y - scaleMollify φ m t ρ' y')| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 (by linarith))

end Scale

variable {n : ℕ}

variable {ψ V1 : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}
  {V' : Fin n → ℝ × EuclideanSpace ℝ (Fin n) → ℝ}

/-- The operator norm of `toEuc`. -/
noncomputable def toEucNorm (n : ℕ) : ℝ :=
  ‖((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n))‖

theorem norm_toEuc_le (f : Fin n → ℝ) : ‖toEuc f‖ ≤ toEucNorm n * ‖f‖ :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm :
    (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm f

theorem toEuc_sub (f g : Fin n → ℝ) : toEuc f - toEuc g = toEuc (f - g) := by
  simp [toEuc]

/-- The Lipschitz constant of `EV` near the boundary. -/
noncomputable def extLip (ψ : ℝ × EuclideanSpace ℝ (Fin n) → ℝ) (θ L H : ℝ) : ℝ :=
  (1 + toEucNorm n) *
    ((H * (∫ q : ℝ × EuclideanSpace ℝ (Fin n), |q.1| ^ θ * |scaleKernel ψ q|) +
      L * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), ‖q.2‖ * |scaleKernel ψ q|) +
      L * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), |ψ q|)

/-- `EV` is Lipschitz on `{|x¹| ≤ 1}` (`θ ≥ ½`). -/
theorem norm_extCoeff_sub_le {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t : ℝ)
    {X X' : ℝ × EuclideanSpace ℝ (Fin n)} (hX : |X.1| ≤ 1) (hX' : |X'.1| ≤ 1) :
    ‖extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t X'‖ ≤ extLip ψ θ L H * ‖X - X'‖ := by
  set CR := H * (∫ q : ℝ × EuclideanSpace ℝ (Fin n), |q.1| ^ θ * |scaleKernel ψ q|) +
      L * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), ‖q.2‖ * |scaleKernel ψ q|
  set CY := L * ∫ q : ℝ × EuclideanSpace ℝ (Fin n), |ψ q|
  have hCR : 0 ≤ CR := add_nonneg
    (mul_nonneg hH (integral_nonneg fun q =>
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
    (mul_nonneg hL (integral_nonneg fun q => mul_nonneg (norm_nonneg _) (abs_nonneg _)))
  have hCY : 0 ≤ CY := mul_nonneg hL (integral_nonneg fun q => abs_nonneg _)
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  have h1 : |X.1| - |X'.1| ≤ ‖X - X'‖ ∧ |X'.1| - |X.1| ≤ ‖X - X'‖ := by
    have := norm_fst_le (X - X')
    rw [Prod.fst_sub, Real.norm_eq_abs] at this
    constructor <;> linarith [abs_abs_sub_abs_le_abs_sub X.1 X'.1, abs_sub_comm X.1 X'.1,
      abs_abs_sub_abs_le_abs_sub X'.1 X.1, le_abs_self (|X.1| - |X'.1|),
      neg_abs_le (|X.1| - |X'.1|)]
  have hρ : |(|X.1| - |X'.1|)| ≤ ‖X - X'‖ := abs_le.2 ⟨by linarith [h1.2], h1.1⟩
  have hy : ‖X.2 - X'.2‖ ≤ ‖X - X'‖ := by
    have := norm_snd_le (X - X'); rwa [Prod.snd_sub] at this
  have hcomp : ∀ {m : ℝ × EuclideanSpace ℝ (Fin n) → ℝ}, IsBoundaryCoeff θ K L H m →
      |scaleMollify ψ m t |X.1| X.2 - scaleMollify ψ m t |X'.1| X'.2| ≤
        (CR + CY) * ‖X - X'‖ := by
    intro m hm
    refine (abs_scaleMollify_sub_le_lip hm hθ hH hψ hψc (abs_nonneg _) hX (abs_nonneg _)
      hX' t X.2 X'.2).trans ?_
    calc CR * |(|X.1| - |X'.1|)| + CY * ‖X.2 - X'.2‖ ≤ CR * ‖X - X'‖ + CY * ‖X - X'‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hρ hCR) (mul_le_mul_of_nonneg_left hy hCY)
      _ = (CR + CY) * ‖X - X'‖ := by ring
  have hnn : 0 ≤ (CR + CY) * ‖X - X'‖ := mul_nonneg (add_nonneg hCR hCY) (norm_nonneg _)
  rw [Prod.norm_def, extLip]
  refine max_le ?_ ?_
  · simp only [extCoeff, Prod.fst_sub, Real.norm_eq_abs]
    refine (hcomp hV).trans ?_
    calc (CR + CY) * ‖X - X'‖ ≤ (1 + toEucNorm n) * ((CR + CY) * ‖X - X'‖) :=
          le_mul_of_one_le_left hnn (by linarith)
      _ = _ := by ring
  · simp only [extCoeff, Prod.snd_sub, toEuc_sub]
    refine (norm_toEuc_le _).trans ?_
    have hf : ‖(fun j => scaleMollify ψ (V' j) t |X.1| X.2) -
        fun j => scaleMollify ψ (V' j) t |X'.1| X'.2‖ ≤ (CR + CY) * ‖X - X'‖ := by
      refine (pi_norm_le_iff_of_nonneg hnn).2 fun j => ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      exact hcomp (hV' j)
    calc toEucNorm n * ‖(fun j => scaleMollify ψ (V' j) t |X.1| X.2) -
          fun j => scaleMollify ψ (V' j) t |X'.1| X'.2‖ ≤
          toEucNorm n * ((CR + CY) * ‖X - X'‖) := mul_le_mul_of_nonneg_left hf hT
      _ ≤ (1 + toEucNorm n) * ((CR + CY) * ‖X - X'‖) :=
          mul_le_mul_of_nonneg_right (by linarith) hnn
      _ = _ := by ring

/-- (S4) `Φ(t, ·)` approximates `A₀ = I + EV(X₀) e₁ᵀ` on the ball of radius `r ≤ 1` about a
boundary point `X₀ = (0, y₀)`, within `2 C r`. -/
theorem approximatesLinearOn_straighten {θ K L H : ℝ} (hV : IsBoundaryCoeff θ K L H V1)
    (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j)) (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (t : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    {r : ℝ} (hr1 : r ≤ 1) :
    ApproximatesLinearOn (straighten ψ V1 V' t)
      (boundaryJac (extCoeff ψ V1 V' t (0, y₀))) (ball (0, y₀) r)
      (Real.toNNReal (2 * extLip ψ θ L H * r)) := by
  intro X hX X' hX'
  set C := extLip ψ θ L H
  have hfst : ∀ {Z : ℝ × EuclideanSpace ℝ (Fin n)}, Z ∈ ball ((0 : ℝ), y₀) r → |Z.1| < r := by
    intro Z hZ
    rw [mem_ball, dist_eq_norm] at hZ
    have := norm_fst_le (Z - (0, y₀))
    rw [Prod.fst_sub, sub_zero, Real.norm_eq_abs] at this
    linarith
  have hX1 : |X.1| ≤ 1 := (hfst hX).le.trans hr1
  have hX'1 : |X'.1| ≤ 1 := (hfst hX').le.trans hr1
  have h01 : |((0 : ℝ), y₀).1| ≤ 1 := by simp
  have hXX0 : ‖X - (0, y₀)‖ < r := by rw [← dist_eq_norm]; exact hX
  have hT : 0 ≤ toEucNorm n := norm_nonneg _
  have hC : 0 ≤ C := by
    change 0 ≤ extLip ψ θ L H
    unfold extLip
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg
      (mul_nonneg hH (integral_nonneg fun q =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
      (mul_nonneg hL (integral_nonneg fun q => mul_nonneg (norm_nonneg _) (abs_nonneg _))))
      (mul_nonneg hL (integral_nonneg fun q => abs_nonneg _)))
  have heq : straighten ψ V1 V' t X - straighten ψ V1 V' t X' -
      boundaryJac (extCoeff ψ V1 V' t (0, y₀)) (X - X') =
      (X.1 - X'.1) • (extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t (0, y₀)) +
        X'.1 • (extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t X') := by
    rw [boundaryJac_apply]
    simp only [straighten, Prod.fst_sub, smul_sub, sub_smul]
    abel
  rw [heq]
  have hd1 : |X.1 - X'.1| ≤ ‖X - X'‖ := by
    have := norm_fst_le (X - X'); rwa [Prod.fst_sub, Real.norm_eq_abs] at this
  have e1 := norm_extCoeff_sub_le hV hV' hθ hH hL hψ hψc t hX1 h01
  have e2 := norm_extCoeff_sub_le hV hV' hθ hH hL hψ hψc t hX1 hX'1
  calc ‖(X.1 - X'.1) • (extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t (0, y₀)) +
        X'.1 • (extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t X')‖
      ≤ |X.1 - X'.1| * ‖extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t (0, y₀)‖ +
        |X'.1| * ‖extCoeff ψ V1 V' t X - extCoeff ψ V1 V' t X'‖ := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ ‖X - X'‖ * (C * r) + r * (C * ‖X - X'‖) := by
        refine add_le_add (mul_le_mul hd1 (e1.trans ?_) (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul (hfst hX').le e2 (norm_nonneg _) ((abs_nonneg _).trans (hfst hX').le))
        exact mul_le_mul_of_nonneg_left hXX0.le hC
    _ = 2 * C * r * ‖X - X'‖ := by ring
    _ ≤ (Real.toNNReal (2 * C * r) : ℝ) * ‖X - X'‖ :=
        mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)

/-- The inverse of `I + v e₁ᵀ`, for `1 + v¹ ≠ 0`. -/
noncomputable def boundaryJacEquiv (v : ℝ × EuclideanSpace ℝ (Fin n)) (hv : 1 + v.1 ≠ 0) :
    (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearEquiv.equivOfInverse (boundaryJac v) (boundaryJac (-(1 + v.1)⁻¹ • v))
    (fun X => by
      rw [boundaryJac_apply, boundaryJac_apply]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.smul_fst, Prod.fst_add, smul_eq_mul,
          smul_smul]
        rw [show (X.1 + X.1 * v.1) * -(1 + v.1)⁻¹ = -X.1 by field_simp, neg_smul]
        abel)
    (fun Y => by
      rw [boundaryJac_apply, boundaryJac_apply]
      refine Prod.ext ?_ ?_
      · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        field_simp
        ring
      · simp only [Prod.snd_add, Prod.smul_snd, Prod.smul_fst, Prod.fst_add, smul_eq_mul,
          smul_smul]
        rw [add_assoc, ← add_smul,
          show Y.1 * -(1 + v.1)⁻¹ + (Y.1 + Y.1 * -(1 + v.1)⁻¹ * v.1) = 0 by field_simp; ring,
          zero_smul, add_zero])

theorem coe_boundaryJacEquiv (v : ℝ × EuclideanSpace ℝ (Fin n)) (hv : 1 + v.1 ≠ 0) :
    ((boundaryJacEquiv v hv : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] _)) = boundaryJac v := rfl

/-- (S4) **Local inverse.** If `1 + V¹(t, y₀) ≠ 0`, then for some `r > 0` the map `Φ(t, ·)` is a
homeomorphism of the ball of radius `r` about `(0, y₀)` onto an open set, and is
anti-Lipschitz there (its inverse is Lipschitz). -/
theorem exists_straighten_openPartialHomeomorph {θ K L H : ℝ}
    (hV : IsBoundaryCoeff θ K L H V1) (hV' : ∀ j, IsBoundaryCoeff θ K L H (V' j))
    (hθ : 1 / 2 ≤ θ) (hH : 0 ≤ H) (hL : 0 ≤ L) (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) (hψ1 : ∫ q, ψ q = 1) (t : ℝ) (y₀ : EuclideanSpace ℝ (Fin n))
    (hv : 1 + V1 (t, y₀) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ e : OpenPartialHomeomorph (ℝ × EuclideanSpace ℝ (Fin n))
      (ℝ × EuclideanSpace ℝ (Fin n)),
      e.source = ball (0, y₀) r ∧ (∀ X, e X = straighten ψ V1 V' t X) ∧
      ∃ K' : ℝ≥0, AntilipschitzWith K' ((ball ((0 : ℝ), y₀) r).domRestrict
        (straighten ψ V1 V' t)) := by
  set v₀ := extCoeff ψ V1 V' t (0, y₀) with hv₀
  have hv₀1 : 1 + v₀.1 ≠ 0 := by rw [hv₀, extCoeff_zero hψ1]; exact hv
  set A := boundaryJacEquiv v₀ hv₀1
  set N : ℝ≥0 := ‖(A.symm : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
    ℝ × EuclideanSpace ℝ (Fin n))‖₊ with hN
  have hN0 : N ≠ 0 := by
    intro h0
    rw [hN, nnNorm_eq_zero] at h0
    have h1 := congrArg (fun T : (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ]
        ℝ × EuclideanSpace ℝ (Fin n) =>
      A (T ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin n))))) h0
    simp at h1
  set C := extLip ψ θ L H
  have hC : 0 ≤ C := by
    change 0 ≤ extLip ψ θ L H
    unfold extLip
    have hT : 0 ≤ toEucNorm n := norm_nonneg _
    exact mul_nonneg (by linarith) (add_nonneg (add_nonneg
      (mul_nonneg hH (integral_nonneg fun q =>
        mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (abs_nonneg _)))
      (mul_nonneg hL (integral_nonneg fun q => mul_nonneg (norm_nonneg _) (abs_nonneg _))))
      (mul_nonneg hL (integral_nonneg fun q => abs_nonneg _)))
  have hNinv : 0 < ((N⁻¹ : ℝ≥0) : ℝ) := by
    rw [NNReal.coe_inv]; exact inv_pos.2 (NNReal.coe_pos.2 (pos_iff_ne_zero.2 hN0))
  set r := min 1 (((N⁻¹ : ℝ≥0) : ℝ) / (4 * C + 4)) with hr
  have hr0 : 0 < r := lt_min one_pos (div_pos hNinv (by linarith))
  have hr1 : r ≤ 1 := min_le_left _ _
  have hf := approximatesLinearOn_straighten (V' := V') hV hV' hθ hH hL hψ hψc t y₀ hr1
  have hc : Subsingleton (ℝ × EuclideanSpace ℝ (Fin n)) ∨
      Real.toNNReal (2 * C * r) < N⁻¹ := by
    right
    rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ (by positivity)]
    have h2 : r ≤ ((N⁻¹ : ℝ≥0) : ℝ) / (4 * C + 4) := min_le_right _ _
    calc 2 * C * r ≤ 2 * C * (((N⁻¹ : ℝ≥0) : ℝ) / (4 * C + 4)) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ < ((N⁻¹ : ℝ≥0) : ℝ) := by
          rw [mul_div_assoc', div_lt_iff₀ (by linarith)]
          nlinarith
  have hf' : ApproximatesLinearOn (straighten ψ V1 V' t)
      ((A : (ℝ × EuclideanSpace ℝ (Fin n)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin n)) :
        (ℝ × EuclideanSpace ℝ (Fin n)) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin n))
      (ball (0, y₀) r) (Real.toNNReal (2 * C * r)) := hf
  exact ⟨r, hr0, hf'.toOpenPartialHomeomorph _ _ hc isOpen_ball,
    hf'.toOpenPartialHomeomorph_source _ _ hc isOpen_ball,
    fun X => by rw [hf'.toOpenPartialHomeomorph_coe _ _ hc isOpen_ball],
    _, hf'.antilipschitzWith hc⟩

end ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
