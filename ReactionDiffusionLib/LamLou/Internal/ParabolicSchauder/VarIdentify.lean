/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Solvability
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WholeSpace

/-!
# Bounded classical solutions on `ℝⁿ × [0, T]` with Hölder data are Hölder solutions (internal)

Let `P u = ∂ₜu − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c u` have coefficients in the bounded parabolic Hölder
space `C_b^{α,α/2}(ℝⁿ × [0, T])`, `0 < α < 1`, with `a` uniformly elliptic. If `w` is bounded
and continuous on `ℝⁿ × [0, T]`, of class `C²` in space and differentiable in time for
`0 < t < T`, solves `P w = g` there classically with `g ∈ C_b^{α,α/2}`, and `w(·, 0) = 0`, then
`w` is (the restriction of) an element of `C_b^{2+α,1+α/2}(ℝⁿ × [0, T])`; in particular its
spatial Hessian and time derivative are parabolically Hölder continuous.

Proof: Tau Ceti solves the Cauchy problem `P v = g`, `v(·, 0) = 0` in `C_b^{2+α,1+α/2}`
(`TauCeti.ParabolicC2HolderSpace.euclideanInitialDataCLE`), and the whole-space comparison
principle for bounded classical functions
(`TauCeti.PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add`)
gives `w = v`. This is the identification step of the interior Schauder regularity with variable
coefficients (used for the existence theory of Lam–Lou, Ch. 4).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.fderiv_fderiv_sub_of_contDiffAt`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.eq_zero_of_whole_space`
* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.exists_parabolicC2Holder_eq`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set Filter Topology TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
open scoped NNReal

section Calculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The second Fréchet derivative of a difference of two functions that are `C²` at `x`. -/
theorem fderiv_fderiv_sub_of_contDiffAt {f g : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x)
    (hg : ContDiffAt ℝ 2 g x) :
    fderiv ℝ (fderiv ℝ fun y ↦ f y - g y) x =
      fderiv ℝ (fderiv ℝ f) x - fderiv ℝ (fderiv ℝ g) x := by
  have hev : fderiv ℝ (fun y ↦ f y - g y) =ᶠ[𝓝 x] fun y ↦ fderiv ℝ f y - fderiv ℝ g y := by
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp)] with y hfy hgy
    exact fderiv_sub (hfy.differentiableAt (by simp)) (hgy.differentiableAt (by simp))
  rw [hev.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp))

end Calculus

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Uniqueness for bounded classical solutions on the whole space.** If `z` is continuous and
bounded on `[0, T] × ℝⁿ`, `C²` in space and differentiable in time for `0 < t < T`, solves
`∂ₜz = aⁱʲ ∂ᵢ∂ⱼz + b · ∇z + c z` there with `a` degenerate elliptic, `tr a ≤ Λ`, `‖b‖ ≤ β`,
`c ≤ γ`, and `z(0, ·) = 0`, then `z = 0` on `[0, T] × ℝⁿ`. -/
theorem eq_zero_of_whole_space {T : ℝ} {z : ℝ → EuclideanSpace ℝ ι → ℝ}
    {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ} {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {c : ℝ → EuclideanSpace ℝ ι → ℝ} {Lam β γ : ℝ}
    (ha : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x (ξ : EuclideanSpace ℝ ι), 0 ≤ (a t x).toQuadraticForm' ξ)
    (htr : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ Lam)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ β)
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ γ) (hγ : 0 ≤ γ)
    (hcont : ContinuousOn (Function.uncurry z) (Icc 0 T ×ˢ univ))
    (hbdd : ∃ M : ℝ, ∀ t ∈ Icc 0 T, ∀ x, |z t x| ≤ M)
    (hcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (z t) x)
    (hdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ z s x) t)
    (heq : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, deriv (fun s ↦ z s x) t =
      ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (z t)) x (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) + fderiv ℝ (z t) x (b t x) + c t x * z t x)
    (hinit : ∀ x, z 0 x = 0) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, z t x = 0 := by
  obtain ⟨M, hM⟩ := hbdd
  have hLam : 0 ≤ |Lam| := abs_nonneg _
  have hβ : 0 ≤ |β| := abs_nonneg _
  have htr' : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (a t x).trace ≤ |Lam| * (1 + ‖x‖ ^ 2) := fun t ht x ↦
    (htr ht x).trans ((le_abs_self Lam).trans
      (le_mul_of_one_le_right hLam (by nlinarith [sq_nonneg ‖x‖])))
  have hb' : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ |β| * (1 + ‖x‖) := fun t ht x ↦
    (hb ht x).trans ((le_abs_self β).trans
      (le_mul_of_one_le_right hβ (by linarith [norm_nonneg x])))
  -- The upper bound for `z` and for `-z`.
  have hup := fun (s : ℝ) (u : ℝ → EuclideanSpace ℝ ι → ℝ) (hu : u = fun t x ↦ s * z t x)
      (hs : s = 1 ∨ s = -1) ↦
    PDE.le_exp_mul_mul_add_mul_of_deriv_le_sum_mul_fderiv_fderiv_add_fderiv_add_mul_add
      (u := u) (a := a) (b := b) (c := c) (T := T) (Lam := |Lam|) (β := |β|) (γ := γ) (M := 0)
      (F := 0) ha htr' hb' hc hγ le_rfl le_rfl
      (by
        subst hu
        exact (continuousOn_const.mul hcont))
      (by
        subst hu
        refine ⟨M, ?_⟩
        rintro _ ⟨⟨t, x⟩, ⟨ht, -⟩, rfl⟩
        have h := hM t ht x
        rcases hs with rfl | rfl
        · simpa using (le_abs_self _).trans h
        · simpa using (neg_le_abs _).trans h)
      (fun t ht x ↦ by
        subst hu
        exact contDiffAt_const.mul (hcd ht x))
      (fun t ht x ↦ by
        subst hu
        exact (differentiableAt_const _).mul (hdiff ht x))
      (fun t ht x ↦ by
        subst hu
        rw [deriv_const_mul _ (hdiff ht x), heq ht x, add_zero]
        rcases hs with rfl | rfl
        · simp only [one_mul]
          exact le_rfl
        · change _ ≤ ∑ i, ∑ j, a t x i j * fderiv ℝ (fderiv ℝ (fun y ↦ -1 * z t y)) x
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
            fderiv ℝ (fun y ↦ -1 * z t y) x (b t x) + c t x * (-1 * z t x)
          have hneg : fderiv ℝ (fun y ↦ -1 * z t y) = fun y ↦ -fderiv ℝ (z t) y :=
            funext fun y ↦ by simp only [neg_one_mul]; exact fderiv_fun_neg
          rw [hneg, fderiv_fun_neg]
          simp only [_root_.neg_apply, mul_neg, Finset.sum_neg_distrib]
          linarith)
      (fun x ↦ by subst hu; simp [hinit x])
  intro t ht x
  have h1 := hup 1 (fun t x ↦ 1 * z t x) rfl (Or.inl rfl) ht x
  have h2 := hup (-1) (fun t x ↦ -1 * z t x) rfl (Or.inr rfl) ht x
  simp only [one_mul, add_zero, mul_zero, neg_mul] at h1 h2
  linarith

variable {α : ℝ≥0} {T : ℝ≥0}

/-- **Identification with the Hölder solution of the Cauchy problem.** Let `a, b, c, g` be in
`C_b^{α,α/2}(ℝⁿ × [0, T])`, `0 < α < 1`, `a` uniformly elliptic, and let `w` be continuous and
bounded on `ℝⁿ × [0, T]`, `C²` in space and differentiable in time for `0 < t < T`, with
`∂ₜw = aⁱʲ ∂ᵢ∂ⱼw + bⁱ ∂ᵢw + c w + g` there and `w(·, 0) = 0`. Then `w` agrees on the slab with
an element of `C_b^{2+α,1+α/2}(ℝⁿ × [0, T])`. -/
theorem exists_parabolicC2Holder_eq (hα₀ : 0 < α) (hα₁ : α < 1) (hT : (0 : ℝ) < T)
    (a : ι → ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (b : ι → HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (c : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    (ha : ∃ lam : ℝ, 0 < lam ∧ ∀ p (ξ : EuclideanSpace ℝ ι),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j p).toQuadraticForm' ξ)
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ ι) 0 T) ℝ)
    {w : EuclideanSpace ℝ ι × ℝ → ℝ} (hcont : ContinuousOn w (univ ×ˢ Icc 0 (T : ℝ)))
    (hbdd : ∃ M : ℝ, ∀ x, ∀ t ∈ Icc 0 (T : ℝ), |w (x, t)| ≤ M)
    (hcd : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, ContDiffAt ℝ 2 (fun y ↦ w (y, t)) x)
    (hdt : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, DifferentiableAt ℝ (fun s ↦ w (x, s)) t)
    (heq : ∀ t (ht : t ∈ Ioo 0 (T : ℝ)) x, deriv (fun s ↦ w (x, s)) t =
      ∑ i, ∑ j, a i j (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fderiv ℝ fun y ↦ w (y, t)) x (EuclideanSpace.single i 1)
            (EuclideanSpace.single j 1) +
        ∑ i, b i (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fun y ↦ w (y, t)) x (EuclideanSpace.single i 1) +
        c (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) * w (x, t) +
        g (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩))
    (hinit : ∀ x, w (x, 0) = 0) :
    ∃ v : ParabolicC2HolderSpace α (EuclideanSpace ℝ ι) ℝ hT,
      ∀ x (t : Icc (0 : ℝ) T), v (slabMk x t) = w (x, t) := by
  set v := (euclideanInitialDataCLE hα₀ hα₁ hT a b c ha).symm (g, 0) with hvdef
  have hPv : euclideanParabolicOperatorL hα₁.le a b c v = g :=
    euclideanParabolicOperatorL_euclideanInitialDataCLE_symm_apply _
  have hv0 : ∀ x, v (slabMk x ⟨0, left_mem_Icc.2 hT.le⟩) = 0 := fun x ↦ by
    rw [hvdef, euclideanInitialDataCLE_symm_apply_slabMk_zero]
    simp
  refine ⟨v, fun x t ↦ ?_⟩
  -- The clamped coefficients and the difference `z = w - v`.
  set τ : ℝ → Icc (0 : ℝ) T := projIcc (0 : ℝ) (T : ℝ) hT.le with hτ
  have hτI : ∀ {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T), τ t = ⟨t, ht⟩ := fun ht ↦ projIcc_of_mem _ ht
  set z : ℝ → EuclideanSpace ℝ ι → ℝ := fun s y ↦ w (y, s) - v (slabMk y (τ s)) with hz
  have hslice : ∀ s, ContDiff ℝ 2 (fun y ↦ v (slabMk y (τ s))) := fun s ↦
    (v.contDiff_spatialSlice (τ s)).of_le (by simp)
  have hvt : ∀ {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) T) (y : EuclideanSpace ℝ ι),
      HasDerivAt (fun r ↦ v (slabMk y (τ r))) (timeDerivL v (slabMk y (τ s))) s := by
    intro s hs y
    have hd := (v.hasTimeDerivWithinAt y (τ s)).hasDerivAt
      (Icc_mem_nhds (by rw [hτI (Ioo_subset_Icc_self hs)]; exact hs.1)
        (by rw [hτI (Ioo_subset_Icc_self hs)]; exact hs.2))
    rw [hτI (Ioo_subset_Icc_self hs)] at hd ⊢
    rw [timeExtension_def] at hd
    exact hd
  have hzero := eq_zero_of_whole_space (T := T) (z := z)
    (a := fun s y ↦ Matrix.of fun i j ↦ a i j (slabMk y (τ s)))
    (b := fun s y ↦ ∑ i, b i (slabMk y (τ s)) • EuclideanSpace.single i 1)
    (c := fun s y ↦ c (slabMk y (τ s))) (Lam := ∑ i, ‖a i i‖) (β := ∑ i, ‖b i‖) (γ := ‖c‖)
    (fun s _ y ξ ↦ by
      obtain ⟨lam, hlam, hle⟩ := ha
      exact (by positivity : 0 ≤ lam * ‖ξ‖ ^ 2).trans (hle _ ξ))
    (fun s _ y ↦ by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
      exact Finset.sum_le_sum fun i _ ↦
        (le_abs_self _).trans (HolderSpace.norm_apply_le (a i i) _))
    (fun s _ y ↦ (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      simpa [norm_smul] using HolderSpace.norm_apply_le (b i) _))
    (fun s _ y ↦ (le_abs_self _).trans (HolderSpace.norm_apply_le c _)) (norm_nonneg c)
    (by
      have h1 : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ ι ↦ w (q.2, q.1))
          (Icc 0 (T : ℝ) ×ˢ univ) :=
        hcont.comp (continuous_snd.prodMk continuous_fst).continuousOn
          (fun q hq ↦ ⟨mem_univ _, hq.1⟩)
      have h2 : Continuous (fun q : ℝ × EuclideanSpace ℝ ι ↦ v (slabMk q.2 (τ q.1))) :=
        (valueL v).continuous.comp (continuous_slabMk.comp (continuous_snd.prodMk
          ((continuous_projIcc (h := hT.le)).comp continuous_fst)))
      exact h1.sub h2.continuousOn)
    (by
      obtain ⟨M, hM⟩ := hbdd
      refine ⟨M + ‖valueL v‖, fun s hs y ↦ ?_⟩
      have h1 := hM y s hs
      have h2 : |v (slabMk y (τ s))| ≤ ‖valueL v‖ := by
        simpa using (valueL v).norm_coe_le_norm (slabMk y (τ s))
      exact (abs_sub _ _).trans (add_le_add h1 h2))
    (fun s hs y ↦ (hcd s hs y).sub (hslice s).contDiffAt)
    (fun s hs y ↦ (hdt s hs y).sub (hvt hs y).differentiableAt)
    (fun s hs y ↦ by
      have hP := congrArg (fun f : HolderSpace α _ ℝ ↦ f (slabMk y (τ s))) hPv
      simp only [euclideanParabolicOperatorL_apply] at hP
      have hsub : fderiv ℝ (fderiv ℝ (z s)) y = fderiv ℝ (fderiv ℝ fun y ↦ w (y, s)) y -
          spatialSecondFDerivL v (slabMk y (τ s)) := by
        rw [fderiv_fderiv_sub_of_contDiffAt (hcd s hs y) (hslice s).contDiffAt,
          v.fderiv_fderiv_eq]
      have hsub1 : fderiv ℝ (z s) y = fderiv ℝ (fun y ↦ w (y, s)) y -
          spatialFDerivL v (slabMk y (τ s)) := by
        change fderiv ℝ (fun y ↦ w (y, s) - v (slabMk y (τ s))) y = _
        rw [fderiv_fun_sub ((hcd s hs y).differentiableAt (by simp))
          ((hslice s).contDiffAt.differentiableAt (by simp)), v.fderiv_eq]
      have hdz : deriv (fun r ↦ z r y) s = deriv (fun r ↦ w (y, r)) s -
          timeDerivL v (slabMk y (τ s)) :=
        ((hdt s hs y).hasDerivAt.sub (hvt hs y)).deriv
      rw [hdz, hsub, hsub1, heq s hs y, ← hτI (Ioo_subset_Icc_self hs)]
      simp only [Matrix.of_apply, _root_.sub_apply, map_sum, map_smul, smul_eq_mul,
        hz]
      rw [← hP]
      simp only [Finset.sum_sub_distrib, mul_sub]
      ring)
    (fun y ↦ by
      simp only [hz]
      rw [hτI (left_mem_Icc.2 hT.le), hinit y, hv0 y, sub_self])
  have h := hzero t.2 x
  simp only [hz, hτI t.2] at h
  linarith

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
