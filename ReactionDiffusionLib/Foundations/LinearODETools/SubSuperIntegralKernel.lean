/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.LinearODETools.MonotoneSchemeSubSuper

/-!
# Sub/supersolution method for integral-kernel operators

This file checks the hypotheses of the abstract monotone scheme (`SubSuper.MonotoneScheme`) for
operators of the form
`T u (x) = h(x) + ∫ G(x, z) F(z, u(z)) dμ(z)`
on an arbitrary measure space `α`, where
* `G ≥ 0` is jointly measurable and `G(x, ·)` is integrable for every `x` (in applications, the
  Green's kernel of `−L + K` on the domain, with the boundary conditions built in; `h` carries
  the boundary data);
* `F(z, ·)` is nondecreasing and continuous on `[lo z, hi z]`, jointly measurable, and bounded
  on the region between the barriers (in applications `F(z, s) = f(z, s) + K s`, with `K` so
  large that `F` is nondecreasing in `s`).

Nothing here depends on the dimension, on the domain being bounded, or on the operator: only
on the three properties above. Result: `SubSuper.exists_minimal_maximal_of_kernel`.
-/

public section
namespace ReactionDiffusionLib.ODE.SubSuper

open Filter Topology Set MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- The operator `T u (x) = h(x) + ∫ G(x, z) F(z, u(z)) dμ(z)`. -/
@[expose] noncomputable def kernelOp (μ : Measure α) (G : α → α → ℝ) (h : α → ℝ) (F : α → ℝ → ℝ)
    (u : α → ℝ) (x : α) : ℝ :=
  h x + ∫ z, G x z * F z (u z) ∂μ

/-- The standing hypotheses on the kernel `G`, the boundary term `h`, the nonlinearity `F` and
the barriers `lo ≤ hi`. -/
structure KernelData (μ : Measure α) (G : α → α → ℝ) (h : α → ℝ) (F : α → ℝ → ℝ)
    (lo hi : α → ℝ) : Prop where
  /-- `G` is jointly measurable. -/
  measurable_G : Measurable (Function.uncurry G)
  /-- `G ≥ 0`. -/
  nonneg_G : ∀ x z, 0 ≤ G x z
  /-- `G(x, ·)` is integrable. -/
  integrable_G : ∀ x, Integrable (G x) μ
  /-- `h` is measurable. -/
  measurable_h : Measurable h
  /-- `F` is jointly measurable. -/
  measurable_F : Measurable (Function.uncurry F)
  /-- `F(z, ·)` is nondecreasing between the barriers. -/
  mono_F : ∀ z a b, lo z ≤ a → a ≤ b → b ≤ hi z → F z a ≤ F z b
  /-- `F(z, ·)` is continuous between the barriers. -/
  continuousOn_F : ∀ z, ContinuousOn (F z) (Icc (lo z) (hi z))
  /-- `F` is bounded between the barriers. -/
  bound_F : ∃ M : ℝ, ∀ z a, lo z ≤ a → a ≤ hi z → |F z a| ≤ M
  /-- `lo` is measurable. -/
  measurable_lo : Measurable lo
  /-- `hi` is measurable. -/
  measurable_hi : Measurable hi
  /-- The barriers are ordered. -/
  le : lo ≤ hi

namespace KernelData

variable {μ : Measure α} {G : α → α → ℝ} {h : α → ℝ} {F : α → ℝ → ℝ} {lo hi : α → ℝ}

/-- `z ↦ G(x, z) F(z, u(z))` is measurable. -/
lemma measurable_integrand (D : KernelData μ G h F lo hi) {u : α → ℝ} (hu : Measurable u)
    (x : α) : Measurable fun z => G x z * F z (u z) := by
  have h1 : Measurable fun z => G x z :=
    D.measurable_G.comp (measurable_const.prodMk measurable_id)
  have h2 : Measurable fun z => F z (u z) :=
    D.measurable_F.comp (measurable_id.prodMk hu)
  exact h1.mul h2

/-- `z ↦ G(x, z) F(z, u(z))` is integrable for `u` between the barriers. -/
lemma integrable_integrand (D : KernelData μ G h F lo hi) {u : α → ℝ} (hu : Measurable u)
    (h1 : lo ≤ u) (h2 : u ≤ hi) (x : α) : Integrable (fun z => G x z * F z (u z)) μ := by
  obtain ⟨M, hM⟩ := D.bound_F
  refine Integrable.mono' ((D.integrable_G x).mul_const M)
    (D.measurable_integrand hu x).aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg_G x z)]
  exact mul_le_mul_of_nonneg_left (hM z (u z) (h1 z) (h2 z)) (D.nonneg_G x z)

/-- `T u` is measurable for measurable `u`. -/
lemma measurable_kernelOp [SFinite μ] (D : KernelData μ G h F lo hi) {u : α → ℝ}
    (hu : Measurable u) : Measurable (kernelOp μ G h F u) := by
  have hm : Measurable fun p : α × α => G p.1 p.2 * F p.2 (u p.2) := by
    have h1 : Measurable fun p : α × α => G p.1 p.2 := D.measurable_G
    have h2 : Measurable fun p : α × α => F p.2 (u p.2) :=
      D.measurable_F.comp (measurable_snd.prodMk (hu.comp measurable_snd))
    exact h1.mul h2
  have hi' : Measurable fun x => ∫ z, G x z * F z (u z) ∂μ :=
    hm.stronglyMeasurable.integral_prod_right'.measurable
  exact D.measurable_h.add hi'

/-- `T` is order preserving between the barriers. -/
lemma kernelOp_mono (D : KernelData μ G h F lo hi) {u v : α → ℝ} (hu : Measurable u)
    (hv : Measurable v) (h1 : lo ≤ u) (h2 : u ≤ v) (h3 : v ≤ hi) :
    kernelOp μ G h F u ≤ kernelOp μ G h F v := by
  intro x
  unfold kernelOp
  have hint := integral_mono (D.integrable_integrand hu h1 (h2.trans h3) x)
    (D.integrable_integrand hv (h1.trans h2) h3 x)
    (fun z => mul_le_mul_of_nonneg_left (D.mono_F z (u z) (v z) (h1 z) (h2 z) (h3 z))
      (D.nonneg_G x z))
  linarith

/-- `T` commutes with pointwise limits of sequences between the barriers (dominated
convergence; no monotonicity of the sequence is needed). -/
lemma kernelOp_tendsto (D : KernelData μ G h F lo hi) {u : ℕ → α → ℝ} {v : α → ℝ}
    (hu : ∀ n, Measurable (u n)) (hb : ∀ n, lo ≤ u n ∧ u n ≤ hi)
    (hlim : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) (x : α) :
    Tendsto (fun n => kernelOp μ G h F (u n) x) atTop (𝓝 (kernelOp μ G h F v x)) := by
  obtain ⟨M, hM⟩ := D.bound_F
  have hv1 : lo ≤ v := fun z => ge_of_tendsto' (hlim z) fun n => (hb n).1 z
  have hv2 : v ≤ hi := fun z => le_of_tendsto' (hlim z) fun n => (hb n).2 z
  have hint : Tendsto (fun n => ∫ z, G x z * F z (u n z) ∂μ) atTop
      (𝓝 (∫ z, G x z * F z (v z) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun z => G x z * M)
      (fun n => (D.measurable_integrand (hu n) x).aestronglyMeasurable)
      ((D.integrable_G x).mul_const M) (fun n => ae_of_all _ fun z => ?_)
      (ae_of_all _ fun z => ?_)
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (D.nonneg_G x z)]
      exact mul_le_mul_of_nonneg_left (hM z (u n z) ((hb n).1 z) ((hb n).2 z)) (D.nonneg_G x z)
    · have hc : ContinuousWithinAt (F z) (Icc (lo z) (hi z)) (v z) :=
        D.continuousOn_F z (v z) ⟨hv1 z, hv2 z⟩
      have ht : Tendsto (fun n => u n z) atTop (𝓝[Icc (lo z) (hi z)] (v z)) :=
        tendsto_nhdsWithin_iff.2
          ⟨hlim z, Eventually.of_forall fun n => ⟨(hb n).1 z, (hb n).2 z⟩⟩
      exact (hc.tendsto.comp ht).const_mul (G x z)
  unfold kernelOp
  exact hint.const_add (h x)

/-- **The kernel operator fits the abstract scheme**, with measurable functions as admissible
class, as soon as `lo ≤ T lo` and `T hi ≤ hi`. -/
theorem monotoneScheme [SFinite μ] (D : KernelData μ G h F lo hi)
    (hsub : lo ≤ kernelOp μ G h F lo) (hsuper : kernelOp μ G h F hi ≤ hi) :
    MonotoneScheme Measurable (kernelOp μ G h F) lo hi where
  le := D.le
  adm_lo := D.measurable_lo
  adm_hi := D.measurable_hi
  adm_map := fun _ hu _ _ => D.measurable_kernelOp hu
  adm_lim := fun _ _ hu hlim =>
    measurable_of_tendsto_metrizable hu (tendsto_pi_nhds.2 hlim)
  mono := fun _ _ hu hv h1 h2 h3 => D.kernelOp_mono hu hv h1 h2 h3
  sub := hsub
  super := hsuper
  lim := fun _ _ hu hb _ hlim x => D.kernelOp_tendsto hu hb hlim x

end KernelData

/-- **Existence between ordered sub- and supersolutions, kernel form.** If `lo ≤ T lo`,
`T hi ≤ hi` and `lo ≤ hi`, where `T u = h + ∫ G F(·, u)` with the standing hypotheses
`KernelData`, then `T` has a minimal and a maximal measurable fixed point between `lo` and
`hi`. -/
theorem exists_minimal_maximal_of_kernel {μ : Measure α} [SFinite μ] {G : α → α → ℝ}
    {h : α → ℝ} {F : α → ℝ → ℝ} {lo hi : α → ℝ} (D : KernelData μ G h F lo hi)
    (hsub : lo ≤ kernelOp μ G h F lo) (hsuper : kernelOp μ G h F hi ≤ hi) :
    ∃ umin umax : α → ℝ,
      kernelOp μ G h F umin = umin ∧ kernelOp μ G h F umax = umax ∧
      Measurable umin ∧ Measurable umax ∧ lo ≤ umin ∧ umin ≤ umax ∧ umax ≤ hi ∧
      ∀ w, Measurable w → kernelOp μ G h F w = w → lo ≤ w → w ≤ hi → umin ≤ w ∧ w ≤ umax := by
  have S := D.monotoneScheme hsub hsuper
  obtain ⟨umin, hfmin, hPmin, hlo, hmin_hi, -, hmin⟩ := S.exists_minimal
  obtain ⟨umax, hfmax, hPmax, hmax_lo, hhi, -, hmax⟩ := S.exists_maximal
  exact ⟨umin, umax, hfmin, hfmax, hPmin, hPmax, hlo,
    hmin umax hPmax hfmax hmax_lo hhi, hhi,
    fun w hw hfw h1 h2 => ⟨hmin w hw hfw h1 h2, hmax w hw hfw h1 h2⟩⟩

end ReactionDiffusionLib.ODE.SubSuper
