/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.Viscosity.NonautonomousHamiltonJacobi
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Local data of a `C¹` test function touching from below

Preparation for `Remark4`, the step "It follows from (H2) and (A.5) that `u` is also a
super-solution associated with `I_k(t)`" in the proof of Proposition 14 of Calvez–Lam
(arXiv:1809.05317v1, p. 20), for a continuous lower bound of `I`.

* `exists_contDiff_eq_on_closedBall`: a function that is `C¹` at a point agrees on a small closed
  ball with a globally `C¹` function (the test functions of Definition 13 are global);
* `exists_radius_of_touchesEvoFromBelowOn`: for a test function `φ` touching `u` from below at
  `(t₀, x₀)`, on a small cylinder `φ ≤ u` and
  `|φ(t, y) − φ(t₀, y) − ∂ₜφ(t₀, x₀)(t − t₀)| ≤ ε |t − t₀|`.
-/

public section

namespace CalvezLam.Internal

open Filter Set Topology Metric TauCeti.PDE

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function that is `C¹` at `x₀` agrees on a closed ball around `x₀` with a globally `C¹`
function. -/
theorem exists_contDiff_eq_on_closedBall {f : E → ℝ} {x₀ : E} (hf : ContDiffAt ℝ 1 f x₀) :
    ∃ g : E → ℝ, ∃ r > 0, ContDiff ℝ 1 g ∧ ∀ y ∈ closedBall x₀ r, g y = f y := by
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf.eventually (by simp))
  let b : ContDiffBump x₀ := ⟨R / 3, R / 2, by positivity, by linarith⟩
  refine ⟨fun y ↦ b y * f y, R / 3, by positivity, contDiff_iff_contDiffAt.mpr fun y ↦ ?_,
    fun y hy ↦ ?_⟩
  · by_cases hy : y ∈ ball x₀ R
    · exact b.contDiffAt.mul (hball y hy)
    · have hns : y ∉ tsupport b := by
        rw [b.tsupport_eq]
        exact fun h ↦ hy (closedBall_subset_ball (show R / 2 < R by linarith) h)
      have h0 : (fun y ↦ b y * f y) =ᶠ[𝓝 y] fun _ ↦ 0 := by
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hns] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq h0
  · have h1 : b y = 1 := b.one_of_mem_closedBall hy
    beta_reduce
    rw [h1, one_mul]

/-- Local inequalities for a `C¹` test function touching `u` from below at an interior point
`(t₀, x₀)` of `(0, T) × E`. -/
theorem exists_radius_of_touchesEvoFromBelowOn {T : ℝ} {u φ : ℝ → E → ℝ} {t₀ : ℝ} {x₀ : E}
    {ε : ℝ} (hε : 0 < ε) (hφ : ContDiffAt ℝ 1 (Function.uncurry φ) (t₀, x₀))
    (htouch : TouchesEvoFromBelowOn (Ioo 0 T) univ u φ t₀ x₀) :
    ∃ r > 0, Icc (t₀ - r) (t₀ + r) ⊆ Ioo 0 T ∧ ∀ t y, |t - t₀| ≤ r → ‖y - x₀‖ ≤ r →
      φ t y ≤ u t y ∧
        |φ t y - φ t₀ y - deriv (fun s ↦ φ s x₀) t₀ * (t - t₀)| ≤ ε * |t - t₀| := by
  rw [touchesEvoFromBelowOn_iff] at htouch
  obtain ⟨ht₀, -, -, hev⟩ := htouch
  have hopen : Ioo 0 T ×ˢ (univ : Set E) ∈ 𝓝 (t₀, x₀) :=
    (isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨ht₀, mem_univ _⟩
  rw [nhdsWithin_eq_nhds.mpr hopen] at hev
  have hdiff : DifferentiableAt ℝ (Function.uncurry φ) (t₀, x₀) :=
    hφ.differentiableAt one_ne_zero
  set D := fderiv ℝ (Function.uncurry φ) (t₀, x₀) with hD
  have hs : HasStrictFDerivAt (Function.uncurry φ) D (t₀, x₀) :=
    hφ.hasStrictFDerivAt hdiff.hasFDerivAt one_ne_zero
  have hq : deriv (fun s ↦ φ s x₀) t₀ = D ((1 : ℝ), (0 : E)) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s, x₀)) ((1 : ℝ), (0 : E)) t₀ :=
      (hasDerivAt_id t₀).prodMk (hasDerivAt_const t₀ x₀)
    exact (hdiff.hasFDerivAt.comp_hasDerivAt t₀ h1).deriv
  have hg : Continuous fun q : ℝ × E ↦ (q, ((t₀, q.2) : ℝ × E)) := by fun_prop
  have hstrict := (hg.tendsto (t₀, x₀)).eventually (hs.isLittleO.def hε)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((hev.and hstrict).and (eventually_of_mem hopen fun q hq ↦ hq.1))
  refine ⟨ρ / 2, by positivity, fun t ht ↦ ?_, fun t y ht hy ↦ ?_⟩
  · refine (hball (t, x₀) ?_).2
    rw [mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  · have hmem : (t, y) ∈ ball (t₀, x₀) ρ := by
      rw [mem_ball, Prod.dist_eq, Real.dist_eq, dist_eq_norm]
      exact max_lt (by linarith) (by linarith)
    obtain ⟨⟨h1, h2⟩, -⟩ := hball (t, y) hmem
    refine ⟨h1, ?_⟩
    have h3 : ((t, y) : ℝ × E) - (t₀, y) = (t - t₀) • ((1 : ℝ), (0 : E)) := by
      simp
    have h4 : ‖((t, y) : ℝ × E) - (t₀, y)‖ = |t - t₀| := by
      simp [Prod.norm_def]
    simp only [Function.uncurry_apply_pair] at h2
    rw [h4, h3, map_smul, smul_eq_mul, ← hq, Real.norm_eq_abs, mul_comm (t - t₀)] at h2
    exact h2

end CalvezLam.Internal
