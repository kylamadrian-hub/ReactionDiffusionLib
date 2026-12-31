/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge

/-!
# Theorem 2.3.1: the coefficient `c` and congruence lemmas (internal)

Lam–Lou, Theorem 2.3.1 (p. 51), choice of the coefficient. The book's proof starts from any `c` as
in Corollary 2.2.11 (nonconstant in `x`, constant time average `ĉ`); the statement needs a Hölder
continuous `m`, so we take the smooth coefficient

  `c(x, t) = sin(2πt) x₁`   (`N ≥ 1`),

which is nonconstant in `x` on every nonempty open set, `1`-periodic, `C^∞`, and has time
average `ĉ ≡ 0`.

* `cfun`, `continuous_cfun`, `contDiff_cfun`, `cfun_per`, `cfun_hat`, `cfun_nonconst`;
* `isPeriodicStrong_congr_eqOn`: a periodic strong solution may be replaced by a function equal
  to it on `Ω̄ × [0, T]` (and the right side by one equal to it on `Ω × (0, T]`);
* `holderOnWith_add_const_mul`: `f + k + η g` is Hölder if `f, g` are (same exponent).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.cfun`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.isPeriodicStrong_congr_eqOn`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- The coefficient `c(x, t) = sin(2πt) x₁` of the construction (`N ≥ 1`). -/
@[expose] def cfun (hN : 1 ≤ N) (X : E × ℝ) : ℝ :=
  Real.sin (2 * Real.pi * X.2) * EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hN⟩ : Fin N) X.1

theorem contDiff_cfun (hN : 1 ≤ N) {n : WithTop ℕ∞} : ContDiff ℝ n (cfun hN) := by
  unfold cfun
  exact (Real.contDiff_sin.comp (contDiff_const.mul contDiff_snd)).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨0, hN⟩ : Fin N)).contDiff.comp contDiff_fst)

theorem continuous_cfun (hN : 1 ≤ N) : Continuous (cfun hN) :=
  (contDiff_cfun hN (n := 0)).continuous

theorem cfun_per (hN : 1 ≤ N) (x : E) (t : ℝ) : cfun hN (x, t + 1) = cfun hN (x, t) := by
  unfold cfun
  rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- The time average of `c` vanishes. -/
theorem cfun_hat (hN : 1 ≤ N) (x : E) : ∫ t in (0 : ℝ)..1, cfun hN (x, t) = 0 := by
  unfold cfun
  simp only
  rw [intervalIntegral.integral_mul_const]
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := 1) Real.sin
    (c := 2 * Real.pi) (by positivity)
  rw [h, integral_sin]
  simp

/-- `c` is nonconstant in `x` on every nonempty open set. -/
theorem cfun_nonconst (hN : 1 ≤ N) {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ t : ℝ, ∃ x ∈ Ω, ∃ y ∈ Ω, cfun hN (x, t) ≠ cfun hN (y, t) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ x₀ hx₀
  set e : E := EuclideanSpace.single (⟨0, hN⟩ : Fin N) (r / 2) with he
  have hy : x₀ + e ∈ Ω := by
    refine hball ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, he, PiLp.norm_single,
      Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  refine ⟨1 / 4, x₀, hx₀, x₀ + e, hy, fun h => ?_⟩
  unfold cfun at h
  have hs : Real.sin (2 * Real.pi * (1 / 4)) = 1 := by
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  simp only [hs, one_mul, map_add, he, EuclideanSpace.coe_proj, PiLp.single_eq_same] at h
  linarith

/-- **Replacing a periodic strong solution by a function equal to it on `Ω̄ × [0, T]`.** -/
theorem isPeriodicStrong_congr_eqOn {Ω : Set E} (hΩ : IsOpen Ω) {T : ℝ} (hT : 0 ≤ T)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E} {c p0 u v f g : E × ℝ → ℝ}
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f)
    (huv : ∀ X ∈ closure Ω ×ˢ Icc 0 T, u X = v X) (hfg : ∀ X ∈ Ω ×ˢ Ioc 0 T, f X = g X) :
    IsPeriodicParabolicStrongSolution Ω T a b c p p0 v g := by
  obtain ⟨hs, hsub, hsup, hper⟩ := h
  have hQ : MeasurableSet (Ω ×ˢ Ioc (0 : ℝ) T) := hΩ.measurableSet.prod measurableSet_Ioc
  have hae : u =ᵐ[volume.restrict (Ω ×ˢ Ioc 0 T)] v :=
    (ae_restrict_iff' hQ).2 (Eventually.of_forall fun X hX =>
      huv X ⟨subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩)
  have hev : ∀ X ∈ Ω ×ˢ Icc 0 T,
      (fun y => v (y, X.2)) =ᶠ[𝓝 X.1] fun y => u (y, X.2) := fun X hX =>
    Filter.mem_of_superset (hΩ.mem_nhds hX.1) fun y hy =>
      (huv (y, X.2) ⟨subset_closure hy, hX.2⟩).symm
  have hfr : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, u X = v X := fun X hX =>
    huv X ⟨frontier_subset_closure hX.1, Ioc_subset_Icc_self hX.2⟩
  obtain ⟨hc1, Du, hDc, hDd, hB⟩ := hsub
  obtain ⟨hc2, Du', hDc', hDd', hB'⟩ := hsup
  refine ⟨fun q hq => Ch02Eig.strongSol_congr_rhs hQ hfg
      (Ch02Evol.strongSol_congr_ae (hs q hq) hae),
    ⟨hc1.congr fun X hX => (huv X hX).symm, Du, hDc,
      fun X hX => (hDd X hX).congr_of_eventuallyEq (hev X hX),
      fun X hX => by rw [← hfr X hX]; exact hB X hX⟩,
    ⟨hc2.congr fun X hX => (huv X hX).symm, Du', hDc',
      fun X hX => (hDd' X hX).congr_of_eventuallyEq (hev X hX),
      fun X hX => by rw [← hfr X hX]; exact hB' X hX⟩, fun x hx => ?_⟩
  rw [← huv (x, 0) ⟨subset_closure hx, le_rfl, hT⟩, ← huv (x, T) ⟨subset_closure hx, hT, le_rfl⟩,
    hper x hx]

/-- `f + k + η g` is `α`-Hölder if `f` and `g` are. -/
theorem holderOnWith_add_const_mul {s : Set (E × ℝ)} {K K' α : ℝ≥0} {f g : E × ℝ → ℝ}
    (hf : HolderOnWith K α f s) (hg : HolderOnWith K' α g s) (k η : ℝ) :
    HolderOnWith (K + Real.toNNReal |η| * K') α (fun X => f X + k + η * g X) s :=
  HolderOnWith.of_dist_le fun x hx y hy => by
    have h1 := hf.dist_le hx hy
    have h2 := hg.dist_le hx hy
    have h3 : dist (η * g x) (η * g y) = |η| * dist (g x) (g y) := by
      rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
    calc dist (f x + k + η * g x) (f y + k + η * g y)
        ≤ dist (f x) (f y) + dist (η * g x) (η * g y) := by
          rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
          calc |f x + k + η * g x - (f y + k + η * g y)|
              = |(f x - f y) + (η * g x - η * g y)| := by ring_nf
            _ ≤ _ := abs_add_le _ _
      _ ≤ K * dist x y ^ (α : ℝ) + |η| * (K' * dist x y ^ (α : ℝ)) := by
          rw [h3]
          exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _ = _ := by
          push_cast
          rw [Real.coe_toNNReal _ (abs_nonneg _)]
          ring

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
