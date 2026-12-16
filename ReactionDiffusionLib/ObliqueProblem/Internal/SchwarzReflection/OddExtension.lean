/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Piecewise

/-!
# The odd extension across the hyperplane `{xₙ = 0}`

In `ℝⁿ = ℝ^{m+1}` write `x = (x', xₙ)` with `xₙ = x (Fin.last m)`, and let
`x* = (x', -xₙ)` be the reflection of `x` in the hyperplane `{xₙ = 0}`
(`lastReflection m`). For a function `V`, defined at least on the closed upper half-space
`{xₙ ≥ 0}`, its odd extension is

`Ṽ x = V x` for `xₙ ≥ 0`, and `Ṽ x = -V x*` for `xₙ < 0`

(`oddExtension m V`). This file proves the elementary properties of `Ṽ` used with the
Schwarz reflection principle: if `V` vanishes on the hyperplane then `Ṽ x* = -Ṽ x`; if `V` is
continuous on `B ∩ {xₙ ≥ 0}` for a ball `B` centred on the hyperplane and vanishes on
`B ∩ {xₙ = 0}`, then `Ṽ` is continuous on `B`; and the integral of `Ṽ` against a kernel `k`
equals the integral over the upper half-space of `V` against the antisymmetrised kernel
`k x - k x*`.

## Main declarations

* `lastReflection`: the reflection `x ↦ x*` as a linear isometry equivalence.
* `oddExtension`: the odd extension `Ṽ`.
* `oddExtension_lastReflection`: `Ṽ x* = -Ṽ x`.
* `continuousOn_oddExtension`: continuity of `Ṽ` on the ball.
* `integral_oddExtension_mul`, `setIntegral_ball_oddExtension_mul`: the odd-extension
  identities for integrals against a kernel.
-/

public section

open Set Metric MeasureTheory

namespace ReactionDiffusionLib.ObliqueProblem

variable {m : ℕ}

/-- The reflection `x* = (x', -xₙ)` of `ℝ^{m+1}` in the hyperplane `{xₙ = 0}`, where
`xₙ = x (Fin.last m)` is the last coordinate. -/
@[expose] noncomputable def lastReflection (m : ℕ) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun y := WithLp.toLp 2 fun i ↦ if i = Fin.last m then -y i else y i
  map_add' x y := by
    ext i
    change (if i = Fin.last m then -(x i + y i) else x i + y i) =
      (if i = Fin.last m then -x i else x i) + (if i = Fin.last m then -y i else y i)
    split_ifs <;> ring
  map_smul' c x := by
    ext i
    change (if i = Fin.last m then -(c * x i) else c * x i) =
      c * (if i = Fin.last m then -x i else x i)
    split_ifs <;> ring
  invFun y := WithLp.toLp 2 fun i ↦ if i = Fin.last m then -y i else y i
  left_inv y := by
    ext i
    change (if i = Fin.last m then -(if i = Fin.last m then -y i else y i)
      else if i = Fin.last m then -y i else y i) = y i
    split_ifs <;> simp
  right_inv y := by
    ext i
    change (if i = Fin.last m then -(if i = Fin.last m then -y i else y i)
      else if i = Fin.last m then -y i else y i) = y i
    split_ifs <;> simp
  norm_map' y := by
    simp only [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change ‖if i = Fin.last m then -y i else y i‖ ^ 2 = ‖y i‖ ^ 2
    split_ifs <;> simp

theorem lastReflection_apply (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin (m + 1)) :
    lastReflection m y i = if i = Fin.last m then -y i else y i :=
  rfl

/-- The reflection negates the last coordinate. -/
@[simp] theorem lastReflection_apply_last (y : EuclideanSpace ℝ (Fin (m + 1))) :
    lastReflection m y (Fin.last m) = -y (Fin.last m) := by
  simp [lastReflection_apply]

/-- The reflection is an involution. -/
@[simp] theorem lastReflection_lastReflection (y : EuclideanSpace ℝ (Fin (m + 1))) :
    lastReflection m (lastReflection m y) = y := by
  ext i
  rw [lastReflection_apply, lastReflection_apply]
  split_ifs <;> simp

/-- The reflection fixes the points of the hyperplane `{xₙ = 0}`. -/
theorem lastReflection_eq_self {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y (Fin.last m) = 0) : lastReflection m y = y := by
  ext i
  rw [lastReflection_apply]
  split_ifs with h
  · subst h
    simp [hy]
  · rfl

theorem continuous_apply_last :
    Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y (Fin.last m) :=
  (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous

/-- The reflection preserves distances to a point of the hyperplane. -/
theorem dist_lastReflection {c : EuclideanSpace ℝ (Fin (m + 1))} (hc : c (Fin.last m) = 0)
    (y : EuclideanSpace ℝ (Fin (m + 1))) : dist (lastReflection m y) c = dist y c := by
  conv_lhs => rw [← lastReflection_eq_self hc]
  exact LinearIsometryEquiv.dist_map _ _ _

/-- The reflection maps a ball centred on the hyperplane onto itself. -/
theorem lastReflection_mem_ball_iff {c y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ}
    (hc : c (Fin.last m) = 0) : lastReflection m y ∈ ball c r ↔ y ∈ ball c r := by
  rw [mem_ball, mem_ball, dist_lastReflection hc]

/-- The reflection maps a closed ball centred on the hyperplane onto itself. -/
theorem lastReflection_mem_closedBall_iff {c y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ}
    (hc : c (Fin.last m) = 0) : lastReflection m y ∈ closedBall c r ↔ y ∈ closedBall c r := by
  rw [mem_closedBall, mem_closedBall, dist_lastReflection hc]

/-- The reflection maps a sphere centred on the hyperplane onto itself. -/
theorem lastReflection_mem_sphere_iff {c y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ}
    (hc : c (Fin.last m) = 0) : lastReflection m y ∈ sphere c r ↔ y ∈ sphere c r := by
  rw [mem_sphere, mem_sphere, dist_lastReflection hc]

/-- The odd extension `Ṽ` of `V` across the hyperplane `{xₙ = 0}`: `Ṽ x = V x` for
`xₙ ≥ 0` and `Ṽ x = -V x*` for `xₙ < 0`. Only the values of `V` on `{xₙ ≥ 0}` enter. -/
@[expose] noncomputable def oddExtension (m : ℕ) (V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  if 0 ≤ x (Fin.last m) then V x else -V (lastReflection m x)

theorem oddExtension_of_nonneg {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : 0 ≤ x (Fin.last m)) :
    oddExtension m V x = V x := by
  simp [oddExtension, hx]

theorem oddExtension_of_neg {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) < 0) :
    oddExtension m V x = -V (lastReflection m x) := by
  simp [oddExtension, hx.not_ge]

/-- On `{xₙ ≤ 0}` the odd extension is `x ↦ -V x*`, provided `V` vanishes on the
hyperplane. -/
theorem oddExtension_of_nonpos {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hx : x (Fin.last m) ≤ 0)
    (hV : x (Fin.last m) = 0 → V x = 0) :
    oddExtension m V x = -V (lastReflection m x) := by
  rcases hx.lt_or_eq with hx | hx
  · exact oddExtension_of_neg hx
  · rw [oddExtension_of_nonneg hx.ge, lastReflection_eq_self hx, hV hx, neg_zero]

/-- **Oddness.** If `V` vanishes at the points of the hyperplane, then `Ṽ x* = -Ṽ x`. -/
theorem oddExtension_lastReflection {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {x : EuclideanSpace ℝ (Fin (m + 1))} (hV : x (Fin.last m) = 0 → V x = 0) :
    oddExtension m V (lastReflection m x) = -oddExtension m V x := by
  rcases lt_trichotomy (x (Fin.last m)) 0 with hx | hx | hx
  · rw [oddExtension_of_neg hx, oddExtension_of_nonneg (by simp; linarith), neg_neg]
  · rw [lastReflection_eq_self hx, oddExtension_of_nonneg hx.ge, hV hx, neg_zero]
  · rw [oddExtension_of_nonneg hx.le, oddExtension_of_neg (by simpa using hx),
      lastReflection_lastReflection]

/-- **Continuity of the odd extension.** Let `B = ball c r` with `c` on the hyperplane. If `V`
is continuous on `B ∩ {xₙ ≥ 0}` and vanishes on `B ∩ {xₙ = 0}`, then `Ṽ` is continuous
on `B`. -/
theorem continuousOn_oddExtension {V : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hc : c (Fin.last m) = 0)
    (hVc : ContinuousOn V (ball c r ∩ {x | 0 ≤ x (Fin.last m)}))
    (hV0 : ∀ x ∈ ball c r, x (Fin.last m) = 0 → V x = 0) :
    ContinuousOn (oddExtension m V) (ball c r) := by
  have hcl : IsClosed {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 ≤ x (Fin.last m)} :=
    isClosed_le continuous_const continuous_apply_last
  refine ContinuousOn.if (fun x hx ↦ ?_) (hVc.mono ?_) ?_
  · -- On the frontier of `{xₙ ≥ 0}` the last coordinate vanishes.
    rw [frontier_eq_closure_inter_closure, hcl.closure_eq, closure_compl] at hx
    have h1 : 0 ≤ x (Fin.last m) := hx.2.1
    have h2 : x (Fin.last m) ≤ 0 := by
      by_contra h
      exact hx.2.2 (interior_maximal (fun _ hy ↦ le_of_lt hy)
        (continuous_apply_last.isOpen_preimage _ isOpen_Ioi) (not_le.1 h))
    have h0 : x (Fin.last m) = 0 := le_antisymm h2 h1
    simp [lastReflection_eq_self h0, hV0 x hx.1 h0]
  · rw [hcl.closure_eq]
  · have hsub : closure {x : EuclideanSpace ℝ (Fin (m + 1)) | ¬0 ≤ x (Fin.last m)} ⊆
        {x | x (Fin.last m) ≤ 0} :=
      closure_minimal (fun x hx ↦ (not_le.1 hx).le)
        (isClosed_le continuous_apply_last continuous_const)
    refine ContinuousOn.neg (hVc.comp (lastReflection m).continuous.continuousOn ?_)
    intro x hx
    exact ⟨(lastReflection_mem_ball_iff hc).2 hx.1, by simpa using hsub hx.2⟩

theorem measurableSet_lastCoord_pos :
    MeasurableSet {x : EuclideanSpace ℝ (Fin (m + 1)) | 0 < x (Fin.last m)} :=
  measurableSet_lt measurable_const continuous_apply_last.measurable

/-- The hyperplane `{xₙ = 0}` is a Lebesgue null set. -/
theorem volume_lastCoord_eq_zero :
    volume {x : EuclideanSpace ℝ (Fin (m + 1)) | x (Fin.last m) = 0} = 0 := by
  let p : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := EuclideanSpace.proj (Fin.last m)
  have hker : {x : EuclideanSpace ℝ (Fin (m + 1)) | x (Fin.last m) = 0} =
      (LinearMap.ker (p : EuclideanSpace ℝ (Fin (m + 1)) →ₗ[ℝ] ℝ) : Set _) := by
    ext x
    simp [p]
  rw [hker]
  refine Measure.addHaar_submodule _ _ fun htop ↦ ?_
  have h := (Submodule.eq_top_iff'.1 htop) (EuclideanSpace.single (Fin.last m) 1)
  simp [p] at h

/-- **Odd extension against a kernel.** If `Ṽ k` is integrable on `ℝ^{m+1}`, then
`∫ Ṽ k = ∫_{xₙ > 0} V (k - k ∘ *)`, where `*` is the reflection in `{xₙ = 0}`. -/
theorem integral_oddExtension_mul {V k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hint : Integrable fun y ↦ oddExtension m V y * k y) :
    ∫ y, oddExtension m V y * k y =
      ∫ y in {y | 0 < y (Fin.last m)}, V y * (k y - k (lastReflection m y)) := by
  set σ := lastReflection m
  set H : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | 0 < y (Fin.last m)}
  set s : Set (EuclideanSpace ℝ (Fin (m + 1))) := {y | 0 ≤ y (Fin.last m)}
  have hs : MeasurableSet s := measurableSet_le measurable_const continuous_apply_last.measurable
  have hσ : MeasurePreserving σ := σ.measurePreserving
  have hσe : MeasurableEmbedding σ := σ.toHomeomorph.measurableEmbedding
  have hsc : sᶜ = σ ⁻¹' H := by
    ext y
    simp [s, H, σ]
  -- The integrand of the second piece, as a function of the reflected point.
  set g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun z ↦ -(V z * k (σ z))
  have hg : EqOn (fun y ↦ oddExtension m V y * k y) (fun y ↦ g (σ y)) sᶜ := fun y hy ↦ by
    simp only [g, σ, lastReflection_lastReflection,
      oddExtension_of_neg (not_le.1 hy), neg_mul]
  have hf : EqOn (fun y ↦ oddExtension m V y * k y) (fun y ↦ V y * k y) s := fun y hy ↦ by
    simp only [oddExtension_of_nonneg (show 0 ≤ y (Fin.last m) from hy)]
  have hHs : H ⊆ s := fun y (hy : 0 < y (Fin.last m)) ↦ show 0 ≤ y (Fin.last m) from hy.le
  have hsH : s =ᵐ[volume] H := by
    refine (ae_eq_set).2 ⟨measure_mono_null (fun y hy ↦ ?_) volume_lastCoord_eq_zero, ?_⟩
    · exact le_antisymm (not_lt.1 hy.2) hy.1
    · rw [sdiff_eq_empty.2 hHs,
        measure_empty]
  have hint1 : IntegrableOn (fun y ↦ V y * k y) H :=
    ((hint.integrableOn (s := s)).congr_fun hf hs).mono_set hHs
  have hint2 : IntegrableOn g H := by
    rw [← hσ.integrableOn_comp_preimage hσe, ← hsc]
    exact (hint.integrableOn (s := sᶜ)).congr_fun hg hs.compl
  rw [← integral_add_compl hs hint, setIntegral_congr_fun hs hf,
    setIntegral_congr_fun hs.compl hg, setIntegral_congr_set hsH, hsc,
    hσ.setIntegral_preimage_emb hσe, ← integral_add hint1 hint2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [g]
  ring

/-- **Odd extension against a kernel, on a ball.** Let `B = ball c r` with `c` on the
hyperplane and `B⁺ = B ∩ {xₙ > 0}`. If `Ṽ k` is integrable on `B`, then
`∫_B Ṽ k = ∫_{B⁺} V (k - k ∘ *)`. -/
theorem setIntegral_ball_oddExtension_mul {V k : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {c : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hc : c (Fin.last m) = 0)
    (hint : IntegrableOn (fun y ↦ oddExtension m V y * k y) (ball c r)) :
    ∫ y in ball c r, oddExtension m V y * k y =
      ∫ y in ball c r ∩ {y | 0 < y (Fin.last m)},
        V y * (k y - k (lastReflection m y)) := by
  set kB := (ball c r).indicator k
  have hmul : (fun y ↦ oddExtension m V y * kB y) =
      (ball c r).indicator fun y ↦ oddExtension m V y * k y := by
    ext y
    by_cases hy : y ∈ ball c r <;> simp [kB, hy]
  have hint' : Integrable fun y ↦ oddExtension m V y * kB y := by
    rw [hmul]
    exact (integrable_indicator_iff measurableSet_ball).2 hint
  have h := integral_oddExtension_mul hint'
  rw [hmul, integral_indicator measurableSet_ball] at h
  rw [h, inter_comm, ← setIntegral_indicator measurableSet_ball]
  refine setIntegral_congr_fun measurableSet_lastCoord_pos fun y _ ↦ ?_
  by_cases hy : y ∈ ball c r
  · have hy' : lastReflection m y ∈ ball c r := (lastReflection_mem_ball_iff hc).2 hy
    simp [kB, hy, hy']
  · have hy' : lastReflection m y ∉ ball c r := fun h ↦ hy ((lastReflection_mem_ball_iff hc).1 h)
    simp [kB, hy, hy']

end ReactionDiffusionLib.ObliqueProblem
