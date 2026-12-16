/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.FourierX
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import ReactionDiffusionLib.Krylov.Ch02_Parabolic.ParabolicHalfSpace
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Fourier transforms of the time slices on `ℝ^{d+1}_T` (Krylov, proof of Lemma 2.1.1)

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, proof of
Lemma 2.1.1 (p. 47): "Denoting by `ṽ(t, ξ)` the Fourier transform of `v(t, x)` with respect to
`x`, we find `ũ_t(t, ξ) = (λ + A(t, ξ)) ũ(t, ξ) + f̃(t, ξ)`".

For a function `g` on `ℝ^{d+1}_T` which is continuous and bounded and vanishes for large
`|t| + |x|` (the class `C_0` of p. 46), `fxs g (t, ξ)` is the Fourier transform of `g(t, ·)`.
This file proves: `fxs g` is continuous on `ℝ^{d+1}_T`; Parseval's identity integrated in `t`;
differentiation in `t` under the integral; the vanishing of the derivatives of a `C_0` function
where the function vanishes; and the symbols of the spatial derivatives.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal Real

variable {d : ℕ}

/-- The time half-line `{t : T < t}` of `ℝ^{d+1}_T`. -/
def halfLine (T : WithBot ℝ) : Set ℝ := {t | T < (t : WithBot ℝ)}

theorem isOpen_halfLine (T : WithBot ℝ) : IsOpen (halfLine T) := by
  induction T with
  | bot => simp [halfLine]
  | coe T0 =>
    simp only [halfLine, WithBot.coe_lt_coe]
    exact isOpen_Ioi

theorem halfSpace_eq_prod (d : ℕ) (T : WithBot ℝ) : halfSpace d T = halfLine T ×ˢ univ := by
  ext z
  simp [halfSpace, halfLine]

theorem isOpen_halfSpace (d : ℕ) (T : WithBot ℝ) : IsOpen (halfSpace d T) := by
  rw [halfSpace_eq_prod]
  exact (isOpen_halfLine T).prod isOpen_univ

theorem volume_restrict_halfSpace (d : ℕ) (T : WithBot ℝ) :
    volume.restrict (halfSpace d T) = (volume.restrict (halfLine T)).prod volume := by
  rw [halfSpace_eq_prod, Measure.restrict_prod_eq_prod_univ]
  rfl

/-- `g` is continuous and bounded on `Ω` and vanishes at the points of `Ω` with
`|t| + |x| > R` (the class `C_0` of Krylov, p. 46, without derivatives). -/
def IsC0On (Ω : Set (ℝ × (Fin d → ℝ))) (R : ℝ) (g : ℝ × (Fin d → ℝ) → ℂ) : Prop :=
  ContinuousOn g Ω ∧ (∃ C, ∀ z ∈ Ω, ‖g z‖ ≤ C) ∧ ∀ z ∈ Ω, R < |z.1| + ‖z.2‖ → g z = 0

/-- The Fourier transform in `x` of the time slices: `fxs g (t, ξ) = (g(t, ·))^(ξ)`. -/
noncomputable def fxs (g : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  fourierX (fun x => g (z.1, x)) z.2

section Slices

variable {T : WithBot ℝ} {R : ℝ} {g : ℝ × (Fin d → ℝ) → ℂ}

theorem IsC0On.slice_continuous (hg : IsC0On (halfSpace d T) R g) {t : ℝ}
    (ht : t ∈ halfLine T) : Continuous fun x => g (t, x) :=
  hg.1.comp_continuous (by fun_prop) fun _ => ht

theorem IsC0On.slice_eq_zero (hg : IsC0On (halfSpace d T) R g) {t : ℝ} (ht : t ∈ halfLine T)
    {x : Fin d → ℝ} (hx : R < ‖x‖) : g (t, x) = 0 :=
  hg.2.2 (t, x) ht (by linarith [abs_nonneg t])

theorem IsC0On.slice_eq_zero_of_notMem (hg : IsC0On (halfSpace d T) R g) {t : ℝ}
    (ht : t ∈ halfLine T) {x : Fin d → ℝ} (hx : x ∉ closedBall (0 : Fin d → ℝ) R) :
    g (t, x) = 0 :=
  hg.slice_eq_zero ht (by simpa using hx)

theorem IsC0On.slice_hasCompactSupport (hg : IsC0On (halfSpace d T) R g) {t : ℝ}
    (ht : t ∈ halfLine T) : HasCompactSupport fun x => g (t, x) :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun _ hx => hg.slice_eq_zero_of_notMem ht hx

theorem IsC0On.exists_bound (hg : IsC0On (halfSpace d T) R g) :
    ∃ C, ∀ t ∈ halfLine T, ∀ x : Fin d → ℝ,
      ‖g (t, x)‖ ≤ C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x := by
  obtain ⟨C, hC⟩ := hg.2.1
  refine ⟨C, fun t ht x => ?_⟩
  by_cases hx : x ∈ closedBall (0 : Fin d → ℝ) R
  · simpa [indicator_of_mem hx] using hC (t, x) ht
  · simp [indicator_of_notMem hx, hg.slice_eq_zero_of_notMem ht hx]

theorem integrable_ball_indicator (C R : ℝ) :
    Integrable fun x : Fin d → ℝ => C * (closedBall (0 : Fin d → ℝ) R).indicator 1 x :=
  ((integrable_indicator_iff measurableSet_closedBall).2
    (integrableOn_const measure_closedBall_lt_top.ne)).const_mul C

/-- `fxs g` is continuous on `ℝ^{d+1}_T`. -/
theorem IsC0On.continuousOn_fxs (hg : IsC0On (halfSpace d T) R g) :
    ContinuousOn (fxs g) (halfSpace d T) := by
  obtain ⟨C, hC⟩ := hg.exists_bound
  refine continuousOn_of_dominated (bound := fun x => C * (closedBall 0 R).indicator 1 x)
    (fun z hz => ((hg.slice_continuous hz).mul
      (continuous_fourierPhase _)).aestronglyMeasurable)
    (fun z hz => Eventually.of_forall fun x => ?_) (integrable_ball_indicator C R)
    (Eventually.of_forall fun x => ?_)
  · rw [norm_mul, norm_fourierPhase, mul_one]
    exact hC z.1 hz x
  · refine (hg.1.comp (continuous_fst.prodMk continuous_const).continuousOn
      fun z hz => hz).mul (continuous_fourierPhase_left x |>.comp continuous_snd).continuousOn

/-- **Parseval's identity on the time slices**, integrated in `t`. -/
theorem lintegral_fxs_sq {g : ℝ × (Fin d → ℝ) → ℂ}
    (hgm : AEMeasurable (fun z => ‖g z‖ₑ ^ 2) (volume.restrict (halfSpace d T)))
    (hs : ∀ t ∈ halfLine T, Continuous (fun x => g (t, x)) ∧
      HasCompactSupport (fun x => g (t, x))) :
    ∫⁻ t in halfLine T, ∫⁻ ξ, ‖fxs g (t, ξ)‖ₑ ^ 2 =
      ∫⁻ z in halfSpace d T, ‖g z‖ₑ ^ 2 := by
  rw [volume_restrict_halfSpace] at hgm ⊢
  rw [lintegral_prod _ hgm]
  refine setLIntegral_congr_fun (isOpen_halfLine T).measurableSet fun t ht => ?_
  exact lintegral_fourierX_sq (hs t ht).1 (hs t ht).2

/-- **Differentiation in `t`** of the Fourier transform of the slices. -/
theorem hasDerivAt_fxs_time {u ut : ℝ × (Fin d → ℝ) → ℂ} (hu : IsC0On (halfSpace d T) R u)
    (hut : IsC0On (halfSpace d T) R ut)
    (hder : ∀ z ∈ halfSpace d T, HasDerivAt (fun s : ℝ => u (s, z.2)) (ut z) z.1) {t : ℝ}
    (ht : t ∈ halfLine T) (ξ : Fin d → ℝ) :
    HasDerivAt (fun s => fxs u (s, ξ)) (fxs ut (t, ξ)) t := by
  obtain ⟨C, hC⟩ := hut.exists_bound
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := fun s x => u (s, x) * fourierPhase ξ x) (F' := fun s x => ut (s, x) * fourierPhase ξ x)
    (bound := fun x => C * (closedBall 0 R).indicator 1 x)
    ((isOpen_halfLine T).mem_nhds ht) ?_ ?_ ?_ ?_ (integrable_ball_indicator C R) ?_
  · exact h.2
  · filter_upwards [(isOpen_halfLine T).mem_nhds ht] with s hs
    exact ((hu.slice_continuous hs).mul (continuous_fourierPhase _)).aestronglyMeasurable
  · exact ((hu.slice_continuous ht).mul (continuous_fourierPhase _)).integrable_of_hasCompactSupport
      ((hu.slice_hasCompactSupport ht).mul_right)
  · exact ((hut.slice_continuous ht).mul (continuous_fourierPhase _)).aestronglyMeasurable
  · refine Eventually.of_forall fun x s hs => ?_
    rw [norm_mul, norm_fourierPhase, mul_one]
    exact hC s hs x
  · exact Eventually.of_forall fun x s hs => (hder (s, x) hs).mul_const _

end Slices

/-- The derivatives of a `C_0^{1,2}` function vanish where the function vanishes: a
`C^{1,2}(Ω)` function on `ℝ^{d+1}_T` vanishing for `|t| + |x| > R` gives `C_0` functions
`u, u_t, D_i u, D_j D_i u`. -/
theorem IsC12Witness.isC0On {T : WithBot ℝ} {R : ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ} {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : IsC12Witness (halfSpace d T) u ut ux uxx)
    (hR : ∀ z ∈ halfSpace d T, R < |z.1| + ‖z.2‖ → u z = 0) :
    IsC0On (halfSpace d T) R u ∧ IsC0On (halfSpace d T) R ut ∧
      (∀ i, IsC0On (halfSpace d T) R (ux i)) ∧ ∀ i j, IsC0On (halfSpace d T) R (uxx i j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hw
  set U := halfSpace d T ∩ {z : ℝ × (Fin d → ℝ) | R < |z.1| + ‖z.2‖}
  have hU : IsOpen U := (isOpen_halfSpace d T).inter (isOpen_lt continuous_const (by fun_prop))
  have hu0 : ∀ z ∈ U, u z = 0 := fun z hz => hR z hz.1 hz.2
  have hux0 : ∀ i, ∀ z ∈ U, ux i z = 0 := fun i z hz =>
    hasDerivAt_line_eq_zero hU hz hu0 (hasDerivAt_dir_space i (h2 i z hz.1))
  refine ⟨⟨h4.2, h4.1, fun z hz h => hR z hz h⟩, ⟨h5.2, h5.1, fun z hz h => ?_⟩,
    fun i => ⟨(h6 i).2, (h6 i).1, fun z hz h => hux0 i z ⟨hz, h⟩⟩,
    fun i j => ⟨(h7 i j).2, (h7 i j).1, fun z hz h => ?_⟩⟩
  · exact hasDerivAt_line_eq_zero hU ⟨hz, h⟩ hu0 (hasDerivAt_dir_time (h1 z hz))
  · exact hasDerivAt_line_eq_zero hU ⟨hz, h⟩ (hux0 i) (hasDerivAt_dir_space j (h3 i j z hz))

/-- **The symbol of a spatial derivative on the slices**: if `w` is the derivative of `v` along
the `k`-th coordinate lines in `ℝ^{d+1}_T`, then `fxs w = 2πi ξ_k fxs v` on `ℝ^{d+1}_T`. -/
theorem fxs_lineDeriv {T : WithBot ℝ} {R : ℝ} {v w : ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC0On (halfSpace d T) R v) (hw : IsC0On (halfSpace d T) R w) (k : Fin d)
    (hder : ∀ z ∈ halfSpace d T,
      HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 k s)) (w z) (z.2 k))
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ halfSpace d T) :
    fxs w z = (2 * π * Complex.I * z.2 k) * fxs v z :=
  fourierX_lineDeriv (isCompact_closedBall 0 R) (fun _ hx => hv.slice_eq_zero_of_notMem hz hx) k
    (fun x => hasDerivAt_dir_coord (f := fun y => v (z.1, y)) k (hder (z.1, x) hz))
    (hv.slice_continuous hz) (hw.slice_continuous hz) z.2

end ReactionDiffusionLib.Krylov

end
