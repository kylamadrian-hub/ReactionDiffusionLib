/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.Mollify
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong

/-!
# Interior mollification of `W^{2,1}_p` functions (internal)

The passage from classical (`C²`) estimates of Krylov–Safonov type to strong solutions
`u ∈ W^{2,1}_{N+1}` (Lam–Lou, Theorems 1.2.5 and 1.2.7: "a strong solution of `u_t + L u = 0`",
"`u_t + L u ≤ f` in `Q(X_0, R)` in the strong sense") mollifies `u`: the zero extension of `u`
from the interior of `Q`, convolved with the bumps `ρ_k` of radius `1/(k+1)`
(`ReactionDiffusionLib.ParabolicEmbedding.Bounded.mollify`), is smooth, its classical
derivatives at points `X` with `B̄(X, 1/(k+1)) ⊆ interior Q` are the mollified weak derivatives,
and the mollified fields converge in `L^p`.

* `isW21pSobolev_re`: the real form of `IsW21pSobolev` for the complex coercions of real
  functions (as in `IsParabolicStrongSubsolution`).
* `hasLineDerivAt_mollify_indicator`: mollifying the zero extension turns a weak directional
  derivative on an open set into a classical one, away from the boundary.
* `tendsto_eLpNorm_mollify_indicator_sub`: `L^p` convergence of the mollified zero extensions.
* `strong_mollify`: the three statements for `u ∈ W^{2,1}_p(Q)`, `1 ≤ p < ∞`: time derivative,
  first and second spatial derivatives.

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 2, Definition 1.1, p. 16; Ch. 7, proof of Theorem 1.3, p. 156
  (approximation of `W^{2,1}_{n+1,loc}` functions by smooth ones).
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010, §5.3.1.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.ParabolicEmbedding.Bounded
open scoped ENNReal Topology

section General

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]

/-- **Local mollification.** If `f'` is the weak derivative of `f ∈ L^p(Ω)`, `p ≥ 1`, in the
direction `v` on the open set `Ω`, then the mollification of the zero extension of `f` has the
classical directional derivative `(Ω.indicator f')_k (x)` at every `x` with
`B̄(x, 1/(k+1)) ⊆ Ω`. -/
theorem hasLineDerivAt_mollify_indicator {Ω : TopologicalSpace.Opens V} {f f' : V → ℝ} {v : V}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : HasWeakLineDerivOn μ Ω f f' v) (hf : MemLp f p (μ.restrict Ω))
    (k : ℕ) {x : V} (hx : closedBall x (1 / ((k : ℝ) + 1)) ⊆ Ω) :
    HasLineDerivAt ℝ (mollify μ k ((Ω : Set V).indicator f))
      (mollify μ k ((Ω : Set V).indicator f') x) x v := by
  have hf_ext : MemLp ((Ω : Set V).indicator f) p μ :=
    (memLp_indicator_iff_restrict (f := f) Ω.isOpen.measurableSet.nullMeasurableSet).2 hf
  refine h.indicator.hasLineDerivAt_convolution_right (hf_ext.locallyIntegrable hp) _
    (molBump k).contDiff_normed (molBump k).hasCompactSupport_normed x (fun y hy => hx ?_)
  rw [ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right] at hy
  rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact hy

/-- **`L^p` convergence.** For `f ∈ L^p(Ω)`, `1 ≤ p < ∞`, the mollified zero extensions converge
to the zero extension in `L^p`. -/
theorem tendsto_eLpNorm_mollify_indicator_sub {Ω : Set V} (hΩ : MeasurableSet Ω) {f : V → ℝ}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (hf : MemLp f p (μ.restrict Ω)) :
    Tendsto (fun k => eLpNorm (mollify μ k (Ω.indicator f) - Ω.indicator f) p μ) atTop (𝓝 0) :=
  tendsto_eLpNorm_mollify_sub μ hp ((memLp_indicator_iff_restrict hΩ.nullMeasurableSet).2 hf)

end General

variable {n : ℕ}

/-- **Real form of `IsW21pSobolev`.** For real `u` and real derivative fields, membership of the
complex coercions in `W^{2,1}_p(Q)` gives the real `L^p` memberships and the real weak
derivative identities on `interior Q`. -/
theorem isW21pSobolev_re {p : ℝ} {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ))) :
    MemLp u (ENNReal.ofReal p) (volume.restrict Q) ∧
      (∀ i, MemLp (ux i) (ENNReal.ofReal p) (volume.restrict Q)) ∧
      (∀ i j, MemLp (uxx i j) (ENNReal.ofReal p) (volume.restrict Q)) ∧
      MemLp ut (ENNReal.ofReal p) (volume.restrict Q) ∧
      (∀ i, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ u (ux i)
        (EuclideanSpace.single i 1, 0)) ∧
      (∀ i j, HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ (ux i) (uxx i j)
        (EuclideanSpace.single j 1, 0)) ∧
      HasWeakLineDerivOn volume ⟨interior Q, isOpen_interior⟩ u ut (0, 1) := by
  obtain ⟨hu, hux, huxx, hut, hdx, hdxx, hdt⟩ := h
  refine ⟨by simpa using hu.re, fun i => by simpa using (hux i).re,
    fun i j => by simpa using (huxx i j).re, by simpa using hut.re, fun i => ?_, fun i j => ?_, ?_⟩
  · simpa using (hdx i).clm_comp Complex.reCLM
  · simpa using (hdxx i j).clm_comp Complex.reCLM
  · simpa using hdt.clm_comp Complex.reCLM

/-- **Mollification of `u ∈ W^{2,1}_p(Q)`**, `1 ≤ p < ∞`, with `Ω = interior Q` and the zero
extensions `ū = Ω.indicator u`, etc. At every `X` with `B̄(X, 1/(k+1)) ⊆ Ω`:
`∂_t ū_k(X) = (ū_t)_k(X)`, `D_i ū_k(X) = (ū_{x_i})_k(X)` and
`D_j (ū_{x_i})_k(X) = (ū_{x_i x_j})_k(X)` (classical directional derivatives). The mollified
fields converge to the zero extensions in `L^p`. -/
theorem strong_mollify {p : ℝ} (hp : 1 ≤ p) {Q : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    {u ut : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {ux : Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {uxx : Fin n → Fin n → EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (h : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ)) (fun i X => (ux i X : ℂ))
      (fun i j X => (uxx i j X : ℂ))) :
    (∀ (k : ℕ) (X : EuclideanSpace ℝ (Fin n) × ℝ),
      closedBall X (1 / ((k : ℝ) + 1)) ⊆ interior Q →
      HasLineDerivAt ℝ (mollify volume k ((interior Q).indicator u))
          (mollify volume k ((interior Q).indicator ut) X) X (0, 1) ∧
        (∀ i, HasLineDerivAt ℝ (mollify volume k ((interior Q).indicator u))
          (mollify volume k ((interior Q).indicator (ux i)) X) X
          (EuclideanSpace.single i 1, 0)) ∧
        ∀ i j, HasLineDerivAt ℝ (mollify volume k ((interior Q).indicator (ux i)))
          (mollify volume k ((interior Q).indicator (uxx i j)) X) X
          (EuclideanSpace.single j 1, 0)) ∧
    Tendsto (fun k => eLpNorm (mollify volume k ((interior Q).indicator u) -
      (interior Q).indicator u) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
    Tendsto (fun k => eLpNorm (mollify volume k ((interior Q).indicator ut) -
      (interior Q).indicator ut) (ENNReal.ofReal p) volume) atTop (𝓝 0) ∧
    (∀ i, Tendsto (fun k => eLpNorm (mollify volume k ((interior Q).indicator (ux i)) -
      (interior Q).indicator (ux i)) (ENNReal.ofReal p) volume) atTop (𝓝 0)) ∧
    ∀ i j, Tendsto (fun k => eLpNorm (mollify volume k ((interior Q).indicator (uxx i j)) -
      (interior Q).indicator (uxx i j)) (ENNReal.ofReal p) volume) atTop (𝓝 0) := by
  obtain ⟨hu, hux, huxx, hut, hdx, hdxx, hdt⟩ := isW21pSobolev_re h
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  have : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p) := ⟨hp1⟩
  have hpt : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hres : volume.restrict (interior Q) ≤ volume.restrict Q :=
    Measure.restrict_mono interior_subset le_rfl
  have hi : MeasurableSet (interior Q) := isOpen_interior.measurableSet
  refine ⟨fun k X hX => ⟨?_, fun i => ?_, fun i j => ?_⟩,
    tendsto_eLpNorm_mollify_indicator_sub volume hi hpt (hu.mono_measure hres),
    tendsto_eLpNorm_mollify_indicator_sub volume hi hpt (hut.mono_measure hres),
    fun i => tendsto_eLpNorm_mollify_indicator_sub volume hi hpt ((hux i).mono_measure hres),
    fun i j =>
      tendsto_eLpNorm_mollify_indicator_sub volume hi hpt ((huxx i j).mono_measure hres)⟩
  · exact hasLineDerivAt_mollify_indicator volume
      (Ω := ⟨interior Q, isOpen_interior⟩) hp1 hdt (hu.mono_measure hres) k hX
  · exact hasLineDerivAt_mollify_indicator volume
      (Ω := ⟨interior Q, isOpen_interior⟩) hp1 (hdx i) (hu.mono_measure hres) k hX
  · exact hasLineDerivAt_mollify_indicator volume
      (Ω := ⟨interior Q, isOpen_interior⟩) hp1 (hdxx i j) ((hux i).mono_measure hres) k hX

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
