/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContCone
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Resolvent
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting

/-!
# The resolvent `T = (L + k)⁻¹` on `C(Ω̄)`: compact and strongly positive

Lam–Lou, proof of Theorem 1.3.6 (p. 16): for `f ∈ C(Ω̄)`, (1.25) has a unique solution
`v ∈ ∩_{p>1} W^{2,p}(Ω)`; `T : C(Ω̄) → C(Ω̄)`, `T f = v`, is compact by Sobolev imbedding and
strongly positive by the strong maximum principle.

The space `C(Ω̄)` is `C(↥(closure Ω), ℝ)`, with the cone `nonnegCone` of nonnegative functions.
* Linearity of `T` comes from uniqueness of strong solutions
  (`eqOn_closure_of_isObliqueStrongSolution`, `c − k < 0`).
* Boundedness comes from monotonicity (maximum principle): `|T f| ≤ ‖f‖ T 1`.
* Compactness: for each `f`, `T f` is Hölder continuous on `Ω̄` with exponent `m`; the
  Banach–Steinhaus theorem applied to the difference quotients
  `f ↦ (T f(x) − T f(y)) / |x − y|^m` makes the Hölder bound uniform, `≤ C ‖f‖`, and the
  Arzelà–Ascoli theorem gives compactness of the image of the unit ball.
* Strong positivity: `pos_of_isObliqueStrongSolution`; a nonzero `f ≥ 0` on `Ω̄` is nonzero at
  some point of `Ω` by continuity.

## Main statements

* `extendClosure`: a function on `Ω̄` as a function on `ℝ^N` (zero outside `Ω̄`).
* `exists_resolvent_of_solutions`: the abstract construction from solvability with a Hölder bound.
* `setting_exists_resolvent`: `T` exists, is compact and strongly positive, in the setting of
  §1.1 with `N ≥ 1` and `p`, `p_0` Lipschitz on `∂Ω`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, p. 16.
-/

public section

open MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

open scoped Classical in
/-- A continuous function on `Ω̄` as a function on `ℝ^N`, extended by zero outside `Ω̄`. -/
@[expose] noncomputable def extendClosure (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (f : C(closure Ω, ℝ)) : EuclideanSpace ℝ (Fin N) → ℝ :=
  fun x => if h : x ∈ closure Ω then f ⟨x, h⟩ else 0

theorem extendClosure_of_mem (f : C(closure Ω, ℝ)) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ closure Ω) : extendClosure Ω f x = f ⟨x, hx⟩ :=
  by simp [extendClosure, hx]

theorem continuousOn_extendClosure (f : C(closure Ω, ℝ)) :
    ContinuousOn (extendClosure Ω f) (closure Ω) := by
  rw [continuousOn_iff_continuous_domRestrict]
  convert f.continuous using 1
  funext x
  exact extendClosure_of_mem f x.2

/-- A function continuous on `Ω̄` and nonzero at a point of `Ω̄` is nonzero at a point of `Ω`. -/
theorem exists_mem_ne_zero_of_continuousOn_closure {g : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg : ContinuousOn g (closure Ω)) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ closure Ω)
    (h0 : g x₀ ≠ 0) : ∃ x ∈ Ω, g x ≠ 0 := by
  by_contra hcon
  push Not at hcon
  exact h0 (EqOn.of_subset_closure (g := fun _ => (0 : ℝ)) hcon hg continuousOn_const
    subset_closure le_rfl hx₀)

/-- The right-hand side of a strong solution only matters on `Ω`. -/
theorem IsObliqueStrongSolution.congr_source (hΩ : IsOpen Ω)
    {u f f' : EuclideanSpace ℝ (Fin N) → ℝ} (h : IsObliqueStrongSolution Ω a b c p p0 u f)
    (hf : ∀ x ∈ Ω, f x = f' x) : IsObliqueStrongSolution Ω a b c p p0 u f' := by
  obtain ⟨hc, Du, D2u, h1, h2, h3, h4⟩ := h
  refine ⟨hc, Du, D2u, h1, h2, ?_, h4⟩
  filter_upwards [h3, ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  rw [hx, hf x hxΩ]

/-- **The resolvent on `C(Ω̄)`, abstract construction.** Suppose `c' < 0` in `Ω` and every
`f ∈ C(Ω̄)` has a strong solution `v` of `−(a^{ij} D_{ij} v + b^i D_i v + c' v) = f`, `B v = 0`
(`IsObliqueStrongSolution` with coefficient `c'`), Hölder continuous of a fixed exponent `m > 0`
on `Ω̄`. Then `T f = v` defines a compact, strongly positive operator on `C(Ω̄)`. -/
theorem exists_resolvent_of_solutions {c' : EuclideanSpace ℝ (Fin N) → ℝ}
    (hset : IsObliqueEllipticSetting Ω a b c' p p0) (hc : ∀ x ∈ Ω, c' x < 0) {m : ℝ}
    (hm : 0 < m) [CompactSpace (closure Ω)]
    (hex : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
      ∃ v : EuclideanSpace ℝ (Fin N) → ℝ, IsObliqueStrongSolution Ω a b c' p p0 v f ∧
        ∃ M : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * dist x y ^ m) :
    ∃ (T : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
      (sol : C(closure Ω, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ f, IsObliqueStrongSolution Ω a b c' p p0 (sol f) (extendClosure Ω f)) ∧
      (∀ f (x : closure Ω), T f x = sol f x) ∧ IsCompactOperator T ∧
      T '' (nonnegCone (closure Ω) \ {0}) ⊆ interior (nonnegCone (closure Ω)) := by
  have hΩo : IsOpen Ω := setting_isOpen hset
  choose sol hsol M hM using fun f : C(closure Ω, ℝ) => hex _ (continuousOn_extendClosure f)
  have huniq : ∀ f w g, IsObliqueStrongSolution Ω a b c' p p0 w g →
      (∀ x ∈ Ω, g x = extendClosure Ω f x) → ∀ x ∈ closure Ω, w x = sol f x :=
    fun f w g hw hg => eqOn_closure_of_isObliqueStrongSolution hset hc
      (IsObliqueStrongSolution.congr_source hΩo hw hg) (hsol f)
  let Tf : C(closure Ω, ℝ) → C(closure Ω, ℝ) := fun f =>
    ⟨fun x => sol f x, (hsol f).1.domRestrict⟩
  have hadd : ∀ f g, Tf (f + g) = Tf f + Tf g := by
    intro f g
    ext x
    exact (huniq (f + g) _ _ (IsObliqueStrongSolution.add (hsol f) (hsol g)) (fun y hy => by
      simp only [extendClosure_of_mem _ (subset_closure hy), ContinuousMap.add_apply])
      x x.2).symm
  have hsmul : ∀ (t : ℝ) f, Tf (t • f) = t • Tf f := by
    intro t f
    ext x
    exact (huniq (t • f) _ _ (IsObliqueStrongSolution.const_mul (hsol f) t) (fun y hy => by
      simp only [extendClosure_of_mem _ (subset_closure hy), ContinuousMap.smul_apply,
        smul_eq_mul]) x x.2).symm
  let Tl : C(closure Ω, ℝ) →ₗ[ℝ] C(closure Ω, ℝ) :=
    { toFun := Tf, map_add' := hadd, map_smul' := hsmul }
  have hpos : ∀ f : C(closure Ω, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ Tl f x := by
    intro f hf x
    exact nonneg_of_isObliqueStrongSolution hset hc (hsol f)
      ((ae_restrict_iff' hΩo.measurableSet).2 (Eventually.of_forall fun y hy => by
        rw [extendClosure_of_mem _ (subset_closure hy)]; exact hf _)) x x.2
  -- boundedness from monotonicity: `|T f| ≤ ‖f‖ T 1`
  have hbound : ∀ f, ‖Tl f‖ ≤ ‖Tl 1‖ * ‖f‖ := by
    intro f
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    have hfx : |f x| ≤ ‖f‖ := by
      rw [← Real.norm_eq_abs]; exact f.norm_coe_le_norm x
    have h1 := hpos (‖f‖ • 1 - f) (fun y => by
      have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm y)).2
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith) x
    have h2 := hpos (‖f‖ • 1 + f) (fun y => by
      have := (abs_le.1 ((Real.norm_eq_abs _).symm ▸ f.norm_coe_le_norm y)).1
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith) x
    rw [map_sub, map_smul] at h1
    rw [map_add, map_smul] at h2
    simp only [ContinuousMap.sub_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at h1 h2
    have h3 : Tl 1 x ≤ ‖Tl 1‖ := (le_abs_self _).trans
      ((Real.norm_eq_abs _) ▸ (Tl 1).norm_coe_le_norm x)
    have hn : 0 ≤ ‖f‖ := norm_nonneg f
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  let T := Tl.mkContinuous ‖Tl 1‖ hbound
  have hT : ∀ f (x : closure Ω), T f x = sol f x := fun _ _ => rfl
  refine ⟨T, sol, hsol, hT, ?_, ?_⟩
  · -- uniform Hölder bound (Banach–Steinhaus)
    let ι := {xy : closure Ω × closure Ω // xy.1 ≠ xy.2}
    let g : ι → C(closure Ω, ℝ) →L[ℝ] ℝ := fun i => (dist i.1.1 i.1.2 ^ m)⁻¹ •
      ContinuousLinearMap.comp (ContinuousMap.evalCLM ℝ i.1.1 - ContinuousMap.evalCLM ℝ i.1.2) T
    have hg : ∀ i f, ‖g i f‖ * dist i.1.1 i.1.2 ^ m = |T f i.1.1 - T f i.1.2| := by
      intro i f
      have hdm : 0 < dist i.1.1 i.1.2 ^ m := Real.rpow_pos_of_pos (dist_pos.2 i.2) m
      simp only [g, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
        FunLike.coe_sub, Pi.sub_apply, ContinuousMap.evalCLM_apply, smul_eq_mul,
        Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hdm]
      field_simp
    obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun f => ⟨M f, fun i => by
      have hdm : 0 < dist i.1.1 i.1.2 ^ m := Real.rpow_pos_of_pos (dist_pos.2 i.2) m
      rw [← mul_le_mul_iff_left₀ hdm, hg]
      exact hM f _ i.1.1.2 _ i.1.2.2⟩
    have hhol : ∀ f (x y : closure Ω),
        |T f x - T f y| ≤ max C 0 * ‖f‖ * dist x y ^ m := by
      intro f x y
      by_cases hxy : x = y
      · subst hxy; simp only [sub_self, abs_zero]; positivity
      have hdm : 0 < dist x y ^ m := Real.rpow_pos_of_pos (dist_pos.2 hxy) m
      rw [← hg ⟨(x, y), hxy⟩ f]
      refine mul_le_mul_of_nonneg_right ?_ hdm.le
      exact ((g ⟨(x, y), hxy⟩).le_opNorm f).trans (mul_le_mul_of_nonneg_right
        ((hC _).trans (le_max_left _ _)) (norm_nonneg f))
    -- Arzelà–Ascoli
    refine (isCompactOperator_iff_isCompact_closure_image_ball
      (T : C(closure Ω, ℝ) →ₗ[ℝ] C(closure Ω, ℝ)) one_pos).2 ?_
    let e := ContinuousMap.isometryEquivBoundedOfCompact (closure Ω) ℝ
    set A := (T : C(closure Ω, ℝ) →ₗ[ℝ] C(closure Ω, ℝ)) '' ball 0 1 with hA
    have hA' : IsCompact (closure (e '' A)) := by
      refine BoundedContinuousFunction.arzela_ascoli (closedBall 0 ‖T‖) (isCompact_closedBall _ _)
        _ ?_ ?_
      · rintro _ x ⟨_, ⟨f, hf, rfl⟩, rfl⟩
        rw [mem_closedBall, dist_zero_right]
        have hf1 : ‖f‖ < 1 := mem_ball_zero_iff.1 hf
        calc ‖(T f) x‖ ≤ ‖T f‖ := (T f).norm_coe_le_norm x
          _ ≤ ‖T‖ * ‖f‖ := T.le_opNorm f
          _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hf1.le (norm_nonneg _)
          _ = ‖T‖ := mul_one _
      · intro x₀
        refine Metric.equicontinuousAt_of_continuity_modulus
          (fun x => max C 0 * dist x₀ x ^ m) ?_ _ (Eventually.of_forall fun x i => ?_)
        · have hc : Continuous fun x : closure Ω => max C 0 * dist x₀ x ^ m :=
            continuous_const.mul ((continuous_const.dist continuous_id).rpow_const
              fun _ => Or.inr hm.le)
          simpa [Real.zero_rpow hm.ne'] using hc.tendsto x₀
        · obtain ⟨_, ⟨f, hf, rfl⟩, hfe⟩ := i.2
          have hf1 : ‖f‖ < 1 := mem_ball_zero_iff.1 hf
          rw [← hfe, Real.dist_eq]
          calc |(T f) x₀ - (T f) x| ≤ max C 0 * ‖f‖ * dist x₀ x ^ m := hhol f x₀ x
            _ ≤ max C 0 * 1 * dist x₀ x ^ m := by
              gcongr
            _ = max C 0 * dist x₀ x ^ m := by ring
    have hcl : closure A = e.symm '' closure (e '' A) := by
      rw [show e.symm '' closure (e '' A) = e.symm.toHomeomorph '' closure (e '' A) from rfl,
        Homeomorph.image_closure]
      congr 1
      ext f
      simp
    rw [hcl]
    exact hA'.image e.symm.continuous
  · refine image_diff_subset_interior_nonnegCone fun f hf hf0 x => ?_
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact hf0 (ContinuousMap.ext h)
    obtain ⟨y, hy, hy0⟩ := exists_mem_ne_zero_of_continuousOn_closure
      (continuousOn_extendClosure f) x₀.2 (by rw [extendClosure_of_mem _ x₀.2]; exact hx₀)
    exact pos_of_isObliqueStrongSolution hset hc (hsol f)
      ((continuousOn_extendClosure f).mono subset_closure)
      (fun y hy => by rw [extendClosure_of_mem _ (subset_closure hy)]; exact hf _)
      ⟨y, hy, hy0⟩ x x.2

/-- **The resolvent `T = (L + k)⁻¹` on `C(Ω̄)`** (Lam–Lou, proof of Theorem 1.3.6, p. 16): in the
setting of §1.1 with `N ≥ 1` and `p`, `p_0` Lipschitz on `∂Ω`, there are `k` with `c − k ≤ −1` on
`Ω̄` and a compact operator `T` on `C(Ω̄)` with `T(K \ {0}) ⊆ int K` (`K` the cone of nonnegative
functions), `T f` the strong solution of `L v + k v = f`, `B v = 0`. -/
theorem setting_exists_resolvent (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) [CompactSpace (closure Ω)] :
    ∃ k : ℝ, (∀ x ∈ closure Ω, c x - k ≤ -1) ∧
      ∃ (T : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
        (sol : C(closure Ω, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ f, IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 (sol f)
          (extendClosure Ω f)) ∧
        (∀ f (x : closure Ω), T f x = sol f x) ∧ IsCompactOperator T ∧
        T '' (nonnegCone (closure Ω) \ {0}) ⊆ interior (nonnegCone (closure Ω)) := by
  obtain ⟨k, hk, _, _, _, m, hm, hex⟩ := setting_exists_shift_solution hset hN hp hp0
  exact ⟨k, hk, exists_resolvent_of_solutions (setting_sub_const hset k)
    (fun x hx => by linarith [hk x (subset_closure hx)]) hm
    fun f hf => (hex f hf).imp fun _ h => ⟨h.1, h.2.1⟩⟩

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
