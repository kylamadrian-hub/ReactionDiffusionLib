/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongMollify
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-!
# Classical derivatives of the mollified `W^{2,1}_p` function (internal)

The adapter between the line derivatives of `strong_mollify` and the curried classical
derivatives `∂_t u(x, ·)`, `D u(·, t)`, `D² u(·, t)` used by the classical local maximum principle
(`classical_lmp`, in the form of the parabolic ABP estimate). For `u ∈ W^{2,1}_p(Q)`,
`1 ≤ p < ∞`, the mollification `ū_k` of the zero extension is `C²` on `ℝⁿ × ℝ`, and at every
`X = (x, t)` with `B̄(X, 2/(k+1)) ⊆ interior Q`:
`∂_t ū_k(x, t) = (u_t)_k(X)`, `D_i ū_k(·, t)(x) = (u_{x_i})_k(X)`,
`D² ū_k(·, t)(x)(e_i, e_l) = (u_{x_i x_l})_k(X)`.

* `deriv_slice_eq_of_hasLineDerivAt`, `fderiv_slice_eq_of_hasLineDerivAt`,
  `fderiv_fderiv_slice_eq`: the general calculus.
* `contDiff_mollify_indicator`: smoothness of the mollification.
* `mollify_classical`: the identification for `u ∈ W^{2,1}_p(Q)`.

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, proof of Theorem 1.3, p. 156.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal Topology ContDiff

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- The time derivative of a slice from a line derivative in the direction `(0, 1)`. -/
theorem deriv_slice_eq_of_hasLineDerivAt {U : 𝔼 × ℝ → ℝ} {x : 𝔼} {t D : ℝ}
    (hU : DifferentiableAt ℝ U (x, t)) (h : HasLineDerivAt ℝ U D (x, t) (0, 1)) :
    deriv (fun τ => U (x, τ)) t = D := by
  have hp : HasDerivAt (fun τ : ℝ => ((x, τ) : 𝔼 × ℝ)) ((0 : 𝔼), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have h1 : HasDerivAt (fun τ => U (x, τ)) (fderiv ℝ U (x, t) ((0 : 𝔼), (1 : ℝ))) t :=
    hU.hasFDerivAt.comp_hasDerivAt t hp
  rw [h1.deriv]
  exact (hU.hasFDerivAt.hasLineDerivAt _).unique h

/-- A spatial partial derivative of a slice from a line derivative in the direction `(v, 0)`. -/
theorem fderiv_slice_eq_of_hasLineDerivAt {U : 𝔼 × ℝ → ℝ} {x v : 𝔼} {t D : ℝ}
    (hU : DifferentiableAt ℝ U (x, t)) (h : HasLineDerivAt ℝ U D (x, t) (v, 0)) :
    fderiv ℝ (fun y => U (y, t)) x v = D := by
  have hp : HasFDerivAt (fun y : 𝔼 => ((y, t) : 𝔼 × ℝ))
      ((ContinuousLinearMap.id ℝ 𝔼).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
  have h1 : HasFDerivAt (fun y => U (y, t))
      ((fderiv ℝ U (x, t)).comp ((ContinuousLinearMap.id ℝ 𝔼).prod 0)) x :=
    hU.hasFDerivAt.comp x hp
  rw [h1.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_id', id_eq, zero_apply]
  exact (hU.hasFDerivAt.hasLineDerivAt _).unique h

/-- A second spatial derivative of a slice: if `U` is `C²`, `G` is differentiable at `X = (x, t)`,
`G` is the line derivative of `U` in the direction `(w, 0)` near `X` and `H` is the line
derivative of `G` in the direction `(v, 0)` at `X`, then `D² U(·, t)(x)(v, w) = H`. -/
theorem fderiv_fderiv_slice_eq {U G : 𝔼 × ℝ → ℝ} {x v w : 𝔼} {t H : ℝ}
    (hU : ContDiff ℝ 2 U) (hG : DifferentiableAt ℝ G (x, t))
    (hloc : ∀ᶠ Y in 𝓝 ((x, t) : 𝔼 × ℝ), HasLineDerivAt ℝ U (G Y) Y (w, 0))
    (hH : HasLineDerivAt ℝ G H (x, t) (v, 0)) :
    fderiv ℝ (fderiv ℝ (fun y => U (y, t))) x v w = H := by
  set V : 𝔼 → ℝ := fun y => U (y, t) with hV
  have hVc : ContDiff ℝ 2 V := hU.comp (contDiff_id.prodMk contDiff_const)
  have hVd : DifferentiableAt ℝ (fderiv ℝ V) x :=
    ((hVc.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have hcont : Continuous (fun y : 𝔼 => ((y, t) : 𝔼 × ℝ)) := by fun_prop
  have heq : (fun y => fderiv ℝ V y w) =ᶠ[𝓝 x] fun y => G (y, t) := by
    have := hcont.continuousAt.eventually hloc
    filter_upwards [this] with y hy
    exact fderiv_slice_eq_of_hasLineDerivAt (hU.differentiable (by norm_num) _) hy
  have h1 : fderiv ℝ (fun y => fderiv ℝ V y w) x = (fderiv ℝ (fderiv ℝ V) x).flip w := by
    rw [fderiv_clm_apply hVd (differentiableAt_const w)]
    simp
  have h2 : fderiv ℝ (fderiv ℝ V) x v w = fderiv ℝ (fun y => fderiv ℝ V y w) x v := by
    rw [h1]; simp
  rw [h2, heq.fderiv_eq]
  exact fderiv_slice_eq_of_hasLineDerivAt hG hH

/-- The mollification of a locally integrable function is `C²`. -/
theorem contDiff_mollify_two {f : 𝔼 × ℝ → ℝ} (hf : LocallyIntegrable f volume) (k : ℕ) :
    ContDiff ℝ 2 (mollify volume k f) :=
  (molBump k).hasCompactSupport_normed.contDiff_convolution_right _ hf
    ((molBump k).contDiff_normed (n := 2))

/-- **Classical derivatives of the mollification of `u ∈ W^{2,1}_p(Q)`**, `1 ≤ p < ∞`. With
`ū_k = mollify k ((interior Q).indicator u)` and likewise for the derivative fields: `ū_k` is `C²`,
and at every `X = (x, t)` with `B̄(X, 2/(k+1)) ⊆ interior Q`,
`∂_t ū_k(x, t) = (u_t)_k(X)`, `D ū_k(·, t)(x) e_i = (u_{x_i})_k(X)` and
`D² ū_k(·, t)(x)(e_i, e_l) = (u_{x_i x_l})_k(X)`. -/
theorem mollify_classical {p : ℝ} (hp : 1 ≤ p) {Q : Set (𝔼 × ℝ)}
    {u ut : 𝔼 × ℝ → ℝ} {ux : Fin n → 𝔼 × ℝ → ℝ} {uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ}
    (h : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ))) (k : ℕ) :
    ContDiff ℝ 2 (mollify volume k ((interior Q).indicator u)) ∧
    ∀ (x : 𝔼) (t : ℝ), closedBall ((x, t) : 𝔼 × ℝ) (2 / ((k : ℝ) + 1)) ⊆ interior Q →
      deriv (fun τ => mollify volume k ((interior Q).indicator u) (x, τ)) t =
          mollify volume k ((interior Q).indicator ut) (x, t) ∧
        (∀ i, fderiv ℝ (fun y => mollify volume k ((interior Q).indicator u) (y, t)) x
            (EuclideanSpace.single i 1) = mollify volume k ((interior Q).indicator (ux i)) (x, t)) ∧
        ∀ i l, fderiv ℝ (fderiv ℝ (fun y => mollify volume k ((interior Q).indicator u) (y, t)))
            x (EuclideanSpace.single i 1) (EuclideanSpace.single l 1) =
          mollify volume k ((interior Q).indicator (uxx i l)) (x, t) := by
  obtain ⟨hu, hux, huxx, hut, -, -, -⟩ := isW21pSobolev_re h
  obtain ⟨hder, -⟩ := strong_mollify hp h
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have hres : volume.restrict (interior Q) ≤ volume.restrict Q :=
    Measure.restrict_mono interior_subset le_rfl
  have hint {g : 𝔼 × ℝ → ℝ} (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Q)) :
      LocallyIntegrable ((interior Q).indicator g) volume :=
    ((memLp_indicator_iff_restrict isOpen_interior.measurableSet.nullMeasurableSet).2
      (hg.mono_measure hres)).locallyIntegrable hp1
  have hU := contDiff_mollify_two (hint hu) k
  refine ⟨hU, fun x t hX => ?_⟩
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  have hX1 : closedBall ((x, t) : 𝔼 × ℝ) (1 / ((k : ℝ) + 1)) ⊆ interior Q :=
    (closedBall_subset_closedBall (by
      rw [div_le_div_iff_of_pos_right (by positivity)]; norm_num)).trans hX
  have hnear : ∀ᶠ Y in 𝓝 ((x, t) : 𝔼 × ℝ), closedBall Y (1 / ((k : ℝ) + 1)) ⊆ interior Q := by
    filter_upwards [ball_mem_nhds ((x, t) : 𝔼 × ℝ) hk] with Y hY
    refine (closedBall_subset_closedBall' ?_).trans hX
    have h1 := mem_ball.mp hY
    have h2 := dist_comm Y ((x, t) : 𝔼 × ℝ)
    have e : (2 : ℝ) / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    linarith
  have hUd : DifferentiableAt ℝ (mollify volume k ((interior Q).indicator u)) (x, t) :=
    hU.differentiable (by norm_num) _
  refine ⟨deriv_slice_eq_of_hasLineDerivAt hUd (hder k (x, t) hX1).1,
    fun i => fderiv_slice_eq_of_hasLineDerivAt hUd ((hder k (x, t) hX1).2.1 i), fun i l => ?_⟩
  -- second derivatives, through the symmetry of `D²`
  have hsecond : ∀ i l, fderiv ℝ (fderiv ℝ (fun y => mollify volume k
      ((interior Q).indicator u) (y, t))) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single l 1) =
      mollify volume k ((interior Q).indicator (uxx l i)) (x, t) := by
    intro i l
    refine fderiv_fderiv_slice_eq hU ((contDiff_mollify_two (hint (hux l)) k).differentiable
      (by norm_num) _) ?_ ((hder k (x, t) hX1).2.2 l i)
    filter_upwards [hnear] with Y hY
    exact (hder k Y hY).2.1 l
  have hVc : ContDiffAt ℝ 2 (fun y => mollify volume k ((interior Q).indicator u) (y, t)) x :=
    (hU.comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hsym := hVc.isSymmSndFDerivAt (by simp)
  rw [hsym.eq, hsecond l i]

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
