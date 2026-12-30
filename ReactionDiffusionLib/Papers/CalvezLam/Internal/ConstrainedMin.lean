/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.CalvezLam.Internal.DerivWeakLimit
public import ReactionDiffusionLib.Papers.CalvezLam.Internal.ValueBasic
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Minimising curves under a Lipschitz constraint

Section 2 of Calvez–Lam (arXiv:1809.05317v1, p. 7) works with "any minimizing curve `γ` in
(1.4)"; their existence follows from standard methods of the calculus of variations and the a
priori estimates of Lemma 6. This file carries out the first step of the standard method: among
the `R`-Lipschitz curves `γ` with `γ(t) = x`, the action
`∫₀ᵗ L(I(s), γ(s), γ̇(s)) ds + g(γ(0))` attains its minimum.

* `action_le_of_tendsto`: lower semicontinuity of the action along pointwise convergent
  sequences of `R`-Lipschitz curves. Only the subgradient inequality
  `L(i, y, v) + p(i, y, v) · (v' − v) ≤ L(i, y, v')` with a continuous `p` is used (convexity of
  `L` in the velocity), together with the weak convergence of the velocities
  (`tendsto_integral_inner_deriv_sub`);
* `exists_lipschitzWith_minimizer`: existence of the constrained minimiser (Arzelà–Ascoli).

The function `I` is only assumed to have bounded variation on `(0, T)`, and `t ∈ [0, T)`.
-/

public section

namespace CalvezLam.Internal

open MeasureTheory Set Filter Topology InnerProductSpace
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

variable {L : ℝ → 𝔼 → 𝔼 → ℝ} {I : ℝ → ℝ} {g : 𝔼 → ℝ} {T t : ℝ} {R : ℝ≥0} {x : 𝔼}

/-- An `R`-Lipschitz curve with `η(t) = x` stays in the ball of radius `|x| + R t` on
`[0, t]`. -/
theorem norm_le_of_lipschitzWith_of_eq {η : ℝ → 𝔼} (hη : LipschitzWith R η) (hx : η t = x)
    {s : ℝ} (hs : s ∈ Icc 0 t) : ‖η s‖ ≤ ‖x‖ + R * t := by
  have h1 := hη.dist_le_mul s t
  rw [dist_eq_norm, hx, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)] at h1
  have h2 : ‖η s‖ ≤ ‖x‖ + ‖η s - x‖ := by
    simpa using norm_add_le x (η s - x)
  have h3 : (R : ℝ) * -(s - t) ≤ R * t := by nlinarith [hs.1, R.coe_nonneg]
  linarith

/-- Measurability of `s ↦ F(I(s), γ(s), w(s))` on `(0, t]`. -/
theorem aestronglyMeasurable_comp_curve {β : Type*} [TopologicalSpace β] {F : ℝ × 𝔼 × 𝔼 → β}
    (hF : Continuous F) (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) {γ w : ℝ → 𝔼}
    (hγ : Continuous γ) (hw : Measurable w) :
    AEStronglyMeasurable (fun s ↦ F (I s, γ s, w s)) (volume.restrict (Ioc 0 t)) := by
  have hsub : Ioc 0 t ⊆ Ioo 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hIm : AEMeasurable I (volume.restrict (Ioc 0 t)) :=
    (aemeasurable_of_boundedVariationOn hI).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact hF.comp_aestronglyMeasurable (hIm.aestronglyMeasurable.prodMk
    (hγ.aestronglyMeasurable.prodMk hw.aestronglyMeasurable))

/-- A continuous function is bounded on `(−J, J) × B̄(0, K) × B̄(0, R)`. -/
theorem exists_norm_le_of_continuous {β : Type*} [SeminormedAddCommGroup β] {F : ℝ × 𝔼 × 𝔼 → β}
    (hF : Continuous F) (J K R : ℝ) :
    ∃ C : ℝ, ∀ i ∈ Ioo (-J) J, ∀ y v : 𝔼, ‖y‖ ≤ K → ‖v‖ ≤ R → ‖F (i, y, v)‖ ≤ C := by
  have hcomp : IsCompact
      (Icc (-J) J ×ˢ (Metric.closedBall (0 : 𝔼) K ×ˢ Metric.closedBall (0 : 𝔼) R)) :=
    isCompact_Icc.prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨C, fun i hi y v hy hv ↦ hC (i, y, v) ⟨⟨hi.1.le, hi.2.le⟩, by simpa using hy,
    by simpa using hv⟩⟩

/-- **Lower semicontinuity of the action** along a pointwise convergent sequence of `R`-Lipschitz
curves ending at `x`. -/
theorem action_le_of_tendsto (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2))
    {p : ℝ → 𝔼 → 𝔼 → 𝔼} (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
    (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v') (hg : Continuous g)
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) {η : ℕ → ℝ → 𝔼} {v : ℝ → 𝔼}
    (hη : ∀ n, LipschitzWith R (η n)) (hηx : ∀ n, η n t = x) (hv : LipschitzWith R v)
    (hlim : ∀ s, Tendsto (fun n ↦ η n s) atTop (𝓝 (v s))) {m : ℝ}
    (hm : Tendsto (fun n ↦ (∫ s in (0 : ℝ)..t, L (I s) (η n s) (deriv (η n) s)) + g (η n 0))
      atTop (𝓝 m)) :
    (∫ s in (0 : ℝ)..t, L (I s) (v s) (deriv v s)) + g (v 0) ≤ m := by
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hsI : ∀ s ∈ Ioc 0 t, I s ∈ Ioo (-J) J := fun s hs ↦ hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  have hvx : v t = x := tendsto_nhds_unique (hlim t) (by
    simp only [hηx]
    exact tendsto_const_nhds)
  set K : ℝ := ‖x‖ + R * t with hK
  obtain ⟨CL, hCL⟩ := exists_norm_le_of_continuous hL J K R
  obtain ⟨Cp, hCp⟩ := exists_norm_le_of_continuous hp J K R
  have hηK : ∀ n, ∀ s ∈ Ioc 0 t, ‖η n s‖ ≤ K := fun n s hs ↦
    norm_le_of_lipschitzWith_of_eq (hη n) (hηx n) ⟨hs.1.le, hs.2⟩
  have hvK : ∀ s ∈ Ioc 0 t, ‖v s‖ ≤ K := fun s hs ↦
    norm_le_of_lipschitzWith_of_eq hv hvx ⟨hs.1.le, hs.2⟩
  have hdv : ∀ s, ‖deriv v s‖ ≤ R := fun s ↦ norm_deriv_le_of_lipschitz hv
  have hdη : ∀ n s, ‖deriv (η n) s‖ ≤ R := fun n s ↦ norm_deriv_le_of_lipschitz (hη n)
  have hdd : ∀ n s, ‖deriv (η n) s - deriv v s‖ ≤ 2 * R := fun n s ↦
    norm_deriv_sub_deriv_le (hη n) hv s
  have hCp0 : 0 ≤ Cp ∨ t = 0 := by
    rcases ht.1.eq_or_lt with h | h
    · exact Or.inr h.symm
    · exact Or.inl ((norm_nonneg _).trans (hCp (I t) (hsI t ⟨h, le_rfl⟩) (v t) (deriv v t)
        (hvK t ⟨h, le_rfl⟩) (hdv t)))
  rcases hCp0 with hCp0 | rfl
  swap
  · have h0 : Tendsto (fun n ↦ g (η n 0)) atTop (𝓝 (g (v 0))) := (hg.tendsto _).comp (hlim 0)
    simp only [intervalIntegral.integral_same, zero_add] at hm ⊢
    exact (tendsto_nhds_unique h0 hm).le
  set w : ℝ → 𝔼 := fun s ↦ p (I s) (v s) (deriv v s) with hw
  set F : ℕ → ℝ → ℝ := fun n s ↦ L (I s) (η n s) (deriv v s) +
    ⟪p (I s) (η n s) (deriv v s) - w s, deriv (η n) s - deriv v s⟫_ℝ with hF
  have hmeasd : ∀ n, AEStronglyMeasurable (fun s ↦ deriv (η n) s - deriv v s)
      (volume.restrict (Ioc 0 t)) := fun n ↦
    ((measurable_deriv (η n)).sub (measurable_deriv v)).aestronglyMeasurable
  have hwmeas : AEStronglyMeasurable w (volume.restrict (Ioc 0 t)) :=
    aestronglyMeasurable_comp_curve hp hI ht hv.continuous (measurable_deriv v)
  have hFmeas : ∀ n, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 t)) := fun n ↦
    (aestronglyMeasurable_comp_curve hL hI ht (hη n).continuous (measurable_deriv v)).add
      (((aestronglyMeasurable_comp_curve hp hI ht (hη n).continuous
        (measurable_deriv v)).sub hwmeas).inner (hmeasd n))
  have hFbound : ∀ n, ∀ s ∈ Ioc 0 t, ‖F n s‖ ≤ CL + (Cp + Cp) * (2 * R) := fun n s hs ↦ by
    have h1 := hCL (I s) (hsI s hs) (η n s) (deriv v s) (hηK n s hs) (hdv s)
    have h2 := hCp (I s) (hsI s hs) (η n s) (deriv v s) (hηK n s hs) (hdv s)
    have h3 := hCp (I s) (hsI s hs) (v s) (deriv v s) (hvK s hs) (hdv s)
    have h4 : ‖p (I s) (η n s) (deriv v s) - w s‖ ≤ Cp + Cp := (norm_sub_le _ _).trans
      (add_le_add h2 h3)
    have h5 := abs_real_inner_le_norm (p (I s) (η n s) (deriv v s) - w s)
      (deriv (η n) s - deriv v s)
    have h6 := mul_le_mul h4 (hdd n s) (norm_nonneg _) (by positivity)
    rw [Real.norm_eq_abs] at h1 ⊢
    exact (abs_add_le _ _).trans (by linarith)
  have hWbound : ∀ n, ∀ s ∈ Ioc 0 t, ‖⟪w s, deriv (η n) s - deriv v s⟫_ℝ‖ ≤ Cp * (2 * R) :=
    fun n s hs ↦ by
      have h3 := hCp (I s) (hsI s hs) (v s) (deriv v s) (hvK s hs) (hdv s)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul h3 (hdd n s) (norm_nonneg _) hCp0)
  have hFi : ∀ n, IntervalIntegrable (F n) volume 0 t := fun n ↦
    (intervalIntegrable_const (c := CL + (Cp + Cp) * (2 * R))).mono_fun'
      (by rw [uIoc_of_le ht.1]; exact hFmeas n)
      (by
        rw [uIoc_of_le ht.1]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hFbound n)))
  have hWi : ∀ n, IntervalIntegrable (fun s ↦ ⟪w s, deriv (η n) s - deriv v s⟫_ℝ) volume 0 t :=
    fun n ↦ (intervalIntegrable_const (c := Cp * (2 * R))).mono_fun'
      (by rw [uIoc_of_le ht.1]; exact hwmeas.inner (hmeasd n))
      (by
        rw [uIoc_of_le ht.1]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall (hWbound n)))
  have hwi : IntervalIntegrable w volume 0 t :=
    (intervalIntegrable_const (c := Cp)).mono_fun' (by rw [uIoc_of_le ht.1]; exact hwmeas)
      (by
        rw [uIoc_of_le ht.1]
        exact (ae_restrict_iff' measurableSet_Ioc).mpr (Eventually.of_forall fun s hs ↦
          hCp (I s) (hsI s hs) (v s) (deriv v s) (hvK s hs) (hdv s)))
  have hAi : ∀ n, IntervalIntegrable (fun s ↦ L (I s) (η n s) (deriv (η n) s)) volume 0 t :=
    fun n ↦ intervalIntegrable_comp_of_bounded hL hI ht (hη n).continuous.aestronglyMeasurable
      (measurable_deriv (η n)).aestronglyMeasurable (hηK n) (fun s _ ↦ hdη n s)
  -- the limit of the lower bounds
  have hpy : ∀ i u, Continuous fun y ↦ p i y u := fun i u ↦
    hp.comp (by fun_prop : Continuous fun y : 𝔼 ↦ (i, y, u))
  have hLy : ∀ i u, Continuous fun y ↦ L i y u := fun i u ↦
    hL.comp (by fun_prop : Continuous fun y : 𝔼 ↦ (i, y, u))
  have hF_tend : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..t, F n s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, L (I s) (v s) (deriv v s))) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ CL + (Cp + Cp) * (2 * R))
      (Eventually.of_forall fun n ↦ by rw [uIoc_of_le ht.1]; exact hFmeas n)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact hFbound n s hs)
      intervalIntegrable_const (Eventually.of_forall fun s _ ↦ ?_)
    have h1 : Tendsto (fun n ↦ L (I s) (η n s) (deriv v s)) atTop
        (𝓝 (L (I s) (v s) (deriv v s))) := ((hLy (I s) (deriv v s)).tendsto (v s)).comp (hlim s)
    have h2 : Tendsto (fun n ↦ p (I s) (η n s) (deriv v s) - w s) atTop (𝓝 0) := by
      have := (((hpy (I s) (deriv v s)).tendsto (v s)).comp (hlim s)).sub_const (w s)
      simpa [hw] using this
    have h3 : Tendsto (fun n ↦ ⟪p (I s) (η n s) (deriv v s) - w s,
        deriv (η n) s - deriv v s⟫_ℝ) atTop (𝓝 0) := by
      refine squeeze_zero_norm (a := fun n ↦ ‖p (I s) (η n s) (deriv v s) - w s‖ * (2 * R))
        (fun n ↦ ?_) (by simpa using h2.norm.mul_const (2 * (R : ℝ)))
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hdd n s) (norm_nonneg _))
    simpa [hF] using h1.add h3
  have hW := tendsto_integral_inner_deriv_sub ht.1 hη hv (fun s _ ↦ hlim s) hwi
  have hg_t : Tendsto (fun n ↦ g (η n 0)) atTop (𝓝 (g (v 0))) := (hg.tendsto _).comp (hlim 0)
  have hB := (hF_tend.add hW).add hg_t
  rw [add_zero] at hB
  refine le_of_tendsto_of_tendsto' hB hm fun n ↦ ?_
  have h1 : (∫ s in (0 : ℝ)..t, F n s) + ∫ s in (0 : ℝ)..t, ⟪w s, deriv (η n) s - deriv v s⟫_ℝ ≤
      ∫ s in (0 : ℝ)..t, L (I s) (η n s) (deriv (η n) s) := by
    rw [← intervalIntegral.integral_add (hFi n) (hWi n)]
    refine intervalIntegral.integral_mono_on_of_le_Ioo ht.1 ((hFi n).add (hWi n)) (hAi n)
      fun s _ ↦ ?_
    have h2 := hsub (I s) (η n s) (deriv v s) (deriv (η n) s)
    simp only [hF, inner_sub_left]
    linarith
  linarith

/-- **Existence of a minimising curve under a Lipschitz constraint.** Among the `R`-Lipschitz
curves ending at `x` at time `t`, the action attains its minimum. -/
theorem exists_lipschitzWith_minimizer
    (hL : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ L z.1 z.2.1 z.2.2)) {p : ℝ → 𝔼 → 𝔼 → 𝔼}
    (hp : Continuous (fun z : ℝ × 𝔼 × 𝔼 ↦ p z.1 z.2.1 z.2.2))
    (hsub : ∀ i y v v', L i y v + ⟪p i y v, v' - v⟫_ℝ ≤ L i y v') (hg : Continuous g)
    (hI : BoundedVariationOn I (Ioo 0 T)) (ht : t ∈ Ico 0 T) (R : ℝ≥0) (x : 𝔼) :
    ∃ γ : ℝ → 𝔼, LipschitzWith R γ ∧ γ t = x ∧ ∀ η : ℝ → 𝔼, LipschitzWith R η → η t = x →
      (∫ s in (0 : ℝ)..t, L (I s) (γ s) (deriv γ s)) + g (γ 0) ≤
        (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0) := by
  obtain ⟨J, -, hIJ⟩ := exists_mem_Ioo_of_boundedVariationOn hI
  have hsI : ∀ s ∈ Ioc 0 t, I s ∈ Ioo (-J) J := fun s hs ↦ hIJ s ⟨hs.1, hs.2.trans_lt ht.2⟩
  set K : ℝ := ‖x‖ + R * t with hK
  obtain ⟨CL, hCL⟩ := exists_norm_le_of_continuous hL J K R
  obtain ⟨Cg, hCg⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn
    hg.continuousOn
  set S : Set ℝ := {a | ∃ η : ℝ → 𝔼, LipschitzWith R η ∧ η t = x ∧
    a = (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)) + g (η 0)} with hS
  have hne : S.Nonempty := ⟨_, fun _ ↦ x, (LipschitzWith.const x).weaken bot_le, rfl, rfl⟩
  have hbdd : BddBelow S := by
    refine ⟨-(|CL| * t) - Cg, ?_⟩
    rintro a ⟨η, hη, hηx, rfl⟩
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := |CL|)
      (f := fun s ↦ L (I s) (η s) (deriv η s)) (fun s hs ↦ by
        rw [uIoc_of_le ht.1] at hs
        exact (hCL (I s) (hsI s hs) (η s) (deriv η s)
          (norm_le_of_lipschitzWith_of_eq hη hηx ⟨hs.1.le, hs.2⟩)
          (norm_deriv_le_of_lipschitz hη)).trans (le_abs_self CL))
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at h1
    have h2 := hCg (η 0) (by
      rw [mem_closedBall_zero_iff]
      exact norm_le_of_lipschitzWith_of_eq hη hηx ⟨le_rfl, ht.1⟩)
    rw [Real.norm_eq_abs] at h2
    linarith [neg_abs_le (∫ s in (0 : ℝ)..t, L (I s) (η s) (deriv η s)), neg_abs_le (g (η 0))]
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbdd
  choose η hη hηx hηu using huS
  have hmod : Tendsto (fun r : ℝ ↦ (R : ℝ) * r) (𝓝 0) (𝓝 0) := by
    have h : Continuous fun r : ℝ ↦ (R : ℝ) * r := by fun_prop
    simpa using h.tendsto 0
  have hequi : Equicontinuous η := Metric.equicontinuous_of_continuity_modulus
    (fun r ↦ R * r) hmod η fun a b n ↦ (hη n).dist_le_mul a b
  obtain ⟨φ, hφ, v, hconv⟩ :=
    (hequi.equicontinuousOn univ).exists_strictMono_tendstoLocallyUniformlyOn
    isOpen_univ fun s _ ↦ ⟨Metric.closedBall x (R * dist s t), isCompact_closedBall _ _,
      fun n ↦ by
        rw [Metric.mem_closedBall, ← hηx n]
        exact (hη n).dist_le_mul s t⟩
  have hpt : ∀ s, Tendsto (fun n ↦ η (φ n) s) atTop (𝓝 (v s)) := fun s ↦
    hconv.tendsto_at (mem_univ s)
  have hv : LipschitzWith R v := LipschitzWith.of_dist_le_mul fun a b ↦
    le_of_tendsto' ((hpt a).dist (hpt b)) fun n ↦ (hη (φ n)).dist_le_mul a b
  have hvx : v t = x := tendsto_nhds_unique (hpt t) (by
    simp only [hηx]
    exact tendsto_const_nhds)
  have hm : Tendsto (fun n ↦ (∫ s in (0 : ℝ)..t, L (I s) (η (φ n) s) (deriv (η (φ n)) s)) +
      g (η (φ n) 0)) atTop (𝓝 (sInf S)) :=
    (hu.comp hφ.tendsto_atTop).congr fun n ↦ hηu (φ n)
  have hle := action_le_of_tendsto hL hp hsub hg hI ht (fun n ↦ hη (φ n)) (fun n ↦ hηx (φ n)) hv
    hpt hm
  exact ⟨v, hv, hvx, fun ζ hζ hζx ↦ hle.trans (csInf_le hbdd ⟨ζ, hζ, hζx, rfl⟩)⟩

end CalvezLam.Internal
