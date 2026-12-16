/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.SupBound

/-!
# From complex `L`-caloric functions to real ones

Infrastructure for Krylov, GSM 96, Lemma 4.2.5 (p. 102). Krylov's functions are complex valued
(Preface, p. xv) and "`Lu + u_t` vanishes in `Q`" means almost everywhere in `Q` (Preface, p. xv).

* `isCal_re`, `isCal_im`: if `u` is smooth and `Lu + u_t = 0` a.e. in `(0, S) × B_R`, then the real
  and imaginary parts of `u` are `L`-caloric there (`IsCal`): by Fubini and continuity in `x`, the
  equation holds for almost every `t` and every `x ∈ B_R`.
* `abs_dT_le_of_isCal`: for `g` `L`-caloric in `(0, S) × B_R`,
  `|g_t| ≤ κ⁻¹ Σ_{k,l} |g_{x^k x^l}|` at every point of `(0, S) × B_R` (by continuity in `t`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {d : ℕ}

/-- An open set which is almost everywhere avoided is empty. -/
theorem eq_empty_of_ae_notMem {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] {W : Set X} (hW : IsOpen W) (h : ∀ᵐ x ∂μ, x ∉ W) :
    W = ∅ :=
  (hW.measure_eq_zero_iff μ).1 (by rw [ae_iff] at h; simpa using h)

theorem dd_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ × (Fin d → ℝ) → E} (hf : Differentiable ℝ f)
    (v : ℝ × (Fin d → ℝ)) : dd v (fun z => L (f z)) = fun z => L (dd v f z) := by
  funext z
  change fderiv ℝ (L ∘ f) z v = _
  rw [(L.hasFDerivAt.comp z (hf z).hasFDerivAt).fderiv]
  rfl

theorem dxs_clm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) {f : ℝ × (Fin d → ℝ) → E} (hf : ContDiff ℝ ∞ f) :
    ∀ {n : ℕ} (ι : Fin n → Fin d), dxs ι (fun z => L (f z)) = fun z => L (dxs ι f z)
  | 0, _ => rfl
  | _ + 1, ι => by
    rw [dxs_succ, dxs_clm_comp L hf (Fin.tail ι),
      dd_clm_comp L (differentiable_of_smooth (contDiff_dxs hf _))]
    rfl

/-- The equation for a.e. `t ∈ (0, S)` and every `x ∈ B_R`. -/
theorem slice_eq_of_ae {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {S R : ℝ}
    {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ᵐ z ∂(volume.restrict (cyl d S R)), modelOp a (dXXcF u) z + dTcF u z = 0) :
    ∀ᵐ t ∂volume, t ∈ Ioo 0 S → ∀ x ∈ eBall d R,
      modelOp a (dXXcF u) (t, x) + dTcF u (t, x) = 0 := by
  rw [ae_restrict_iff' (measurableSet_cyl S R)] at h
  have h2 := Measure.ae_ae_of_ae_prod (μ := (volume : Measure ℝ))
    (ν := (volume : Measure (Fin d → ℝ))) h
  filter_upwards [h2] with t ht htS
  have hc : Continuous fun x : Fin d → ℝ => modelOp a (dXXcF u) (t, x) + dTcF u (t, x) := by
    have h1 : ∀ i j, Continuous (dXXcF u i j) := fun i j =>
      (contDiff_dd (contDiff_dd hu (dirX i)) (dirX j)).continuous
    have h3 : Continuous (dTcF u) := (contDiff_dd hu dirT).continuous
    simp only [modelOp]
    refine Continuous.add (continuous_finsetSum _ fun i _ => continuous_finsetSum _
      fun j _ => continuous_const.mul ((h1 i j).comp (by fun_prop))) (h3.comp (by fun_prop))
  have hW := eq_empty_of_ae_notMem (μ := (volume : Measure (Fin d → ℝ)))
    ((isOpen_eBall R).inter (isOpen_ne_fun hc continuous_const)) (by
      filter_upwards [ht] with x hx hmem
      exact hmem.2 (hx ⟨htS, hmem.1⟩))
  intro x hx
  by_contra hne
  have : x ∈ (eBall d R ∩ {x | modelOp a (dXXcF u) (t, x) + dTcF u (t, x) ≠ 0}) := ⟨hx, hne⟩
  rw [hW] at this
  exact this

/-- The image of a solution under a real-linear map `ℂ → ℝ` commuting with real scalars (for
example the real or the imaginary part) is `L`-caloric. -/
theorem isCal_of_clm {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {S R : ℝ}
    {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ᵐ z ∂(volume.restrict (cyl d S R)), modelOp a (dXXcF u) z + dTcF u z = 0)
    (L : ℂ →L[ℝ] ℝ) (hL : ∀ (c : ℝ) (w : ℂ), L ((c : ℂ) * w) = c * L w) :
    IsCal a S R fun z => L (u z) := by
  have hd := fun {f : ℝ × (Fin d → ℝ) → ℂ} (hf : ContDiff ℝ ∞ f) => differentiable_of_smooth hf
  refine ⟨L.contDiff.comp hu, ?_⟩
  filter_upwards [slice_eq_of_ae hu h] with t ht htS x hx
  have he := congrArg L (ht htS x hx)
  rw [dd_clm_comp L (hd hu)]
  simp only [modelOp, map_add, map_sum, hL, map_zero] at he
  rw [← he, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [dd_clm_comp L (hd hu), dd_clm_comp L (hd (contDiff_dd hu _))]
  rfl

theorem isCal_re {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {S R : ℝ}
    {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ᵐ z ∂(volume.restrict (cyl d S R)), modelOp a (dXXcF u) z + dTcF u z = 0) :
    IsCal a S R fun z => (u z).re :=
  isCal_of_clm hu h Complex.reCLM fun c w => by simp

theorem isCal_im {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {S R : ℝ}
    {u : ℝ × (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u)
    (h : ∀ᵐ z ∂(volume.restrict (cyl d S R)), modelOp a (dXXcF u) z + dTcF u z = 0) :
    IsCal a S R fun z => (u z).im :=
  isCal_of_clm hu h Complex.imCLM fun c w => by simp

/-- **`|g_t| ≤ κ⁻¹ Σ |g_{x^k x^l}|` everywhere** in the cylinder. -/
theorem abs_dT_le_of_isCal {κ : ℝ} (hκ : 0 < κ) {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {S R : ℝ} {g : ℝ × (Fin d → ℝ) → ℝ} (hg : IsCal a S R g) :
    ∀ z ∈ cyl d S R, |dd dirT g z| ≤
      κ⁻¹ * ∑ k, ∑ l, |dd (dirX l) (dd (dirX k) g) z| := by
  intro z hz
  set F : ℝ → ℝ := fun t => |dd dirT g (t, z.2)| -
    κ⁻¹ * ∑ k, ∑ l, |dd (dirX l) (dd (dirX k) g) (t, z.2)| with hF
  have hFc : Continuous F := by
    have h1 := (contDiff_dd hg.1 dirT).continuous
    have h2 : ∀ k l, Continuous (dd (dirX l) (dd (dirX k) g)) := fun k l =>
      (contDiff_dd (contDiff_dd hg.1 _) _).continuous
    refine ((h1.comp (by fun_prop)).abs).sub (continuous_const.mul
      (continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
        ((h2 k l).comp (by fun_prop)).abs))
  have hW := eq_empty_of_ae_notMem (μ := (volume : Measure ℝ))
    (isOpen_Ioo.inter (isOpen_lt continuous_const hFc)) (by
      filter_upwards [hg.2] with t ht hmem
      have he := ht hmem.1 z.2 hz.2
      have : F t ≤ 0 := by
        rw [hF, sub_nonpos]
        have : dd dirT g (t, z.2) =
            -∑ k, ∑ l, a t k l * dd (dirX l) (dd (dirX k) g) (t, z.2) := by linarith
        rw [this, abs_neg, Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (ha.abs_entry_le hκ _ _ _) (abs_nonneg _)
      exact absurd hmem.2 (not_lt.2 this))
  have hz1 : F z.1 ≤ 0 := by
    by_contra hpos
    have : z.1 ∈ Ioo 0 S ∩ {t | 0 < F t} := ⟨hz.1, not_le.1 hpos⟩
    rw [hW] at this
    exact this
  simpa [hF, sub_nonpos] using hz1

end ReactionDiffusionLib.Krylov

end
