/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.UniqueDiff
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Prod
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# Hölder continuity of a `C¹` periodic coefficient on `Ω̄ × ℝ` (internal)

Lam–Lou, Theorem 2.3.2 assumes `m ∈ C²(Ω̄ × ℝ)`, `T`-periodic in `t` (here `T = 1`). Downstream
lemmas need `m` Hölder continuous on `Ω̄ × ℝ`. A function `C¹` up to the boundary is Lipschitz on
`Ω̄ × ℝ` (product metric): in `t` by the mean value theorem, in `x` with a constant uniform in
`t` because `Ω̄` is quasiconvex (two boundary points are joined in `Ω` by three segments of total
length `≤ C |x − y|`, as in `DiffusionDependence.exists_lipschitzOnWith_frontier`, with the
constant made explicit here). A bounded Lipschitz function is `α`-Hölder for `0 ≤ α ≤ 1`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.exists_frontier_shift`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.exists_abs_sub_le_frontier`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.exists_abs_sub_le_of_mem`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.holderOnWith_of_contDiffOn`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open Set Metric Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.DiffusionDependence
open scoped NNReal ENNReal RealInnerProductSpace

variable {N : ℕ}

/-- **Shifted segments between boundary points**, with constants depending only on `Ω`: two
boundary points at distance `δ < δ₀` are joined inside `Ω` by the segments
`x → x + Aδ v`, `x + Aδ v → y + Aδ v`, `y + Aδ v → y` (`|v| = 1`). -/
theorem exists_frontier_shift {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ A δ0 : ℝ, 0 < A ∧ 0 < δ0 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, 0 < dist x y →
      dist x y < δ0 → ∃ v : EuclideanSpace ℝ (Fin N), ‖v‖ = 1 ∧
        (∀ τ ∈ Ioc 0 (A * dist x y), x + τ • v ∈ Ω) ∧
        (∀ τ ∈ Ioc 0 (A * dist x y), y + τ • v ∈ Ω) ∧
        segment ℝ (x + (A * dist x y) • v) (y + (A * dist x y) • v) ⊆ Ω := by
  obtain ⟨ρ, hρ, hpos, hneg, hgr, -⟩ :=
    ParamDependence.hasDefiningFunction_of_isSmoothConnectedDomain hΩ
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hgrad : ∀ x ∈ frontier Ω, fderiv ℝ ρ x ≠ 0 := fun x hx h0 => by
    have := hgr x hx
    simp [h0] at this
  rcases (frontier Ω).eq_empty_or_nonempty with he | hne
  · refine ⟨1, 1, one_pos, one_pos, fun x hx => ?_⟩
    rw [he] at hx
    exact hx.elim
  obtain ⟨R, L1, G0, m, hR, hL1, hG0, hm, hmx⟩ :=
    exists_definingFunction_bounds hΩs.isBounded hρ hgrad hne
  have hρd : Differentiable ℝ ρ := hρ.differentiable (by norm_num)
  have hρ0 : ∀ x ∈ frontier Ω, ρ x = 0 := fun x hx =>
    eq_zero_of_mem_frontier hΩo hρd.continuous hpos hneg hx
  have hnearB : ∀ x ∈ frontier Ω, ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ 1 →
      x + w ∈ closedBall (0 : EuclideanSpace ℝ (Fin N)) (R + 1) := by
    intro x hx w hw
    have := hR (frontier_subset_closure hx)
    rw [mem_closedBall, dist_zero_right] at this ⊢
    linarith [norm_add_le x w]
  have taylor : ∀ x ∈ frontier Ω, ∀ w : EuclideanSpace ℝ (Fin N), ‖w‖ ≤ 1 →
      fderiv ℝ ρ x w - L1 * ‖w‖ ^ 2 ≤ ρ (x + w) := by
    intro x hx w hw
    have h := abs_sub_sub_fderiv_le hρd (convex_closedBall _ _) hL1
      (by simpa using hnearB x hx 0 (by simp)) (hnearB x hx w hw)
    rw [hρ0 x hx, sub_zero] at h
    linarith [neg_abs_le (ρ (x + w) - fderiv ℝ ρ x w)]
  obtain ⟨x₀, hx₀⟩ := hne
  have hG0' : 0 ≤ G0 := (norm_nonneg _).trans (hG0 x₀ (by simpa using hnearB x₀ hx₀ 0 (by simp)))
  set A := (G0 + 1) / m with hA
  have hA0 : 0 < A := by positivity
  set c1 : ℝ := (L1 : ℝ) + 1 with hc1
  have hc10 : 0 < c1 := by positivity
  have hL1c : (L1 : ℝ) ≤ c1 := by linarith
  set δ0 := min (1 / (A + 1)) (min (m / (2 * c1 * (A + 1))) (1 / (2 * c1 * (A + 1) ^ 2)))
    with hδ0
  have hδ00 : 0 < δ0 := by positivity
  refine ⟨A, δ0, hA0, hδ00, fun x hx y hy hδp hδs => ?_⟩
  set δ := dist x y with hδ
  -- the shift direction `v = ∇ρ(x)/|∇ρ(x)|`
  set Gx := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ ρ x)
    with hGx
  set a := ‖fderiv ℝ ρ x‖ with ha
  have hGn : ‖Gx‖ = a := LinearIsometryEquiv.norm_map _ _
  have hma : m ≤ a := hmx x hx
  have ha0 : 0 < a := hm.trans_le hma
  set v := a⁻¹ • Gx with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos ha0, hGn, inv_mul_cancel₀ ha0.ne']
  have hav : fderiv ℝ ρ x v = a := by
    rw [← InnerProductSpace.toDual_symm_apply, ← hGx, hv, inner_smul_right,
      real_inner_self_eq_norm_sq, hGn]
    field_simp
  set t := A * δ with ht
  have ht0 : 0 < t := by positivity
  have hA1δ : (A + 1) * δ < 1 := by
    have := (lt_of_lt_of_le hδs (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  have hsm1 : c1 * ((A + 1) * δ) < m / 2 := by
    have := (lt_of_lt_of_le hδs ((min_le_right _ _).trans (min_le_left _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have hsm2 : c1 * (A + 1) ^ 2 * δ < 1 / 2 := by
    have := (lt_of_lt_of_le hδs ((min_le_right _ _).trans (min_le_right _ _)))
    rw [lt_div_iff₀ (by positivity)] at this
    nlinarith
  have htδ : t + δ = (A + 1) * δ := by rw [ht]; ring
  have htm : t * m = (G0 + 1) * δ := by
    rw [ht, hA]; field_simp
  have hL1t : (L1 : ℝ) * (t + δ) < m / 2 := by
    rw [htδ]
    calc (L1 : ℝ) * ((A + 1) * δ) ≤ c1 * ((A + 1) * δ) := by gcongr
      _ < m / 2 := hsm1
  have hτv : ∀ τ : ℝ, 0 < τ → τ ≤ t → ‖τ • v‖ = τ ∧ ‖τ • v‖ ≤ 1 := fun τ hτ hτt => by
    rw [norm_smul, hv1, mul_one, Real.norm_of_nonneg hτ.le]
    exact ⟨rfl, by linarith⟩
  have hxs : ∀ τ ∈ Ioc 0 t, x + τ • v ∈ Ω := by
    intro τ ⟨hτ, hτt⟩
    by_contra hc
    obtain ⟨hn, hn1⟩ := hτv τ hτ hτt
    have h1 := taylor x hx (τ • v) hn1
    rw [map_smul, hav, hn, smul_eq_mul] at h1
    have h2 := hneg _ hc
    have h3 : (L1 : ℝ) * τ < a := by
      have : (L1 : ℝ) * τ ≤ L1 * (t + δ) := by gcongr; linarith
      linarith
    have h4 : 0 < τ * (a - L1 * τ) := mul_pos hτ (by linarith)
    nlinarith
  have hys : ∀ τ ∈ Ioc 0 t, y + τ • v ∈ Ω := by
    intro τ ⟨hτ, hτt⟩
    by_contra hc
    obtain ⟨hn, hn1⟩ := hτv τ hτ hτt
    have h1 := taylor y hy (τ • v) hn1
    rw [map_smul, hn, smul_eq_mul] at h1
    have h2 := hneg _ hc
    have hdiff : |fderiv ℝ ρ y v - fderiv ℝ ρ x v| ≤ L1 * δ := by
      have e : fderiv ℝ ρ y v - fderiv ℝ ρ x v = (fderiv ℝ ρ y - fderiv ℝ ρ x) v := rfl
      rw [e, ← Real.norm_eq_abs]
      refine ((fderiv ℝ ρ y - fderiv ℝ ρ x).le_opNorm v).trans ?_
      rw [hv1, mul_one, ← dist_eq_norm, hδ, dist_comm x y]
      exact hL1.dist_le_mul y (by simpa using hnearB y hy 0 (by simp)) x
        (by simpa using hnearB x hx 0 (by simp))
    have h3 : a - L1 * δ ≤ fderiv ℝ ρ y v := by
      rw [← hav]; linarith [neg_abs_le (fderiv ℝ ρ y v - fderiv ℝ ρ x v)]
    have h4 : (L1 : ℝ) * δ + L1 * τ < a := by
      have : (L1 : ℝ) * δ + L1 * τ ≤ L1 * (t + δ) := by
        have := mul_le_mul_of_nonneg_left hτt (NNReal.coe_nonneg L1); linarith
      linarith
    have h5 : 0 < τ * (a - L1 * δ - L1 * τ) := mul_pos hτ (by linarith)
    nlinarith
  have hmid : ∀ σ ∈ Icc (0 : ℝ) 1, x + t • v + σ • (y - x) ∈ Ω := by
    intro σ ⟨hσ0, hσ1⟩
    by_contra hc
    set w := t • v + σ • (y - x) with hw
    have hyx : ‖y - x‖ = δ := by rw [← dist_eq_norm, dist_comm]
    have hwn : ‖w‖ ≤ t + δ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul t v, norm_smul σ (y - x), hv1, hyx, Real.norm_of_nonneg ht0.le,
        Real.norm_of_nonneg hσ0]
      nlinarith
    have hw1 : ‖w‖ ≤ 1 := by linarith
    have h1 := taylor x hx w hw1
    have h2 := hneg (x + w) (by rw [hw, ← add_assoc]; exact hc)
    have hDw : fderiv ℝ ρ x w = t * a + σ * fderiv ℝ ρ x (y - x) := by
      rw [hw, map_add, map_smul (fderiv ℝ ρ x) t v, map_smul (fderiv ℝ ρ x) σ (y - x), hav,
        smul_eq_mul, smul_eq_mul]
    have hDyx : |fderiv ℝ ρ x (y - x)| ≤ G0 * δ := by
      rw [← Real.norm_eq_abs, ← hyx]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        (hG0 x (by simpa using hnearB x hx 0 (by simp))) (norm_nonneg _))
    have h3 : σ * fderiv ℝ ρ x (y - x) ≥ -(G0 * δ) := by
      have := neg_abs_le (fderiv ℝ ρ x (y - x))
      have h' : σ * |fderiv ℝ ρ x (y - x)| ≤ G0 * δ := by
        calc σ * |fderiv ℝ ρ x (y - x)| ≤ 1 * (G0 * δ) := by gcongr
          _ = G0 * δ := one_mul _
      have : σ * fderiv ℝ ρ x (y - x) ≥ σ * (-|fderiv ℝ ρ x (y - x)|) :=
        mul_le_mul_of_nonneg_left this hσ0
      linarith
    have h4 : (L1 : ℝ) * ‖w‖ ^ 2 ≤ c1 * (t + δ) ^ 2 := by
      have : ‖w‖ ^ 2 ≤ (t + δ) ^ 2 := by gcongr
      calc (L1 : ℝ) * ‖w‖ ^ 2 ≤ c1 * ‖w‖ ^ 2 := by gcongr
        _ ≤ c1 * (t + δ) ^ 2 := by gcongr
    have h5 : c1 * (t + δ) ^ 2 < δ / 2 := by
      rw [htδ]
      have := mul_lt_mul_of_pos_right hsm2 hδp
      have e : c1 * ((A + 1) * δ) ^ 2 = c1 * (A + 1) ^ 2 * δ * δ := by ring
      rw [e]
      linarith
    have h6 : t * m ≤ t * a := mul_le_mul_of_nonneg_left hma ht0.le
    linarith
  refine ⟨v, hv1, hxs, hys, ?_⟩
  rw [segment_eq_image']
  rintro _ ⟨σ, hσ, rfl⟩
  have := hmid σ hσ
  convert this using 1
  module

/-- **Uniform Lipschitz bound on `∂Ω`**: there are `C, δ₀ > 0` depending only on `Ω` such that
`|f x − f y| ≤ max (K C) (2P/δ₀) |x − y|` on `∂Ω` for every `f` continuous on `Ω̄`,
differentiable in `Ω` with `|Df| ≤ K` there, and `|f| ≤ P` on `Ω̄`. -/
theorem exists_abs_sub_le_frontier {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ C δ0 : ℝ, 0 < C ∧ 0 < δ0 ∧ ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ) (K P : ℝ),
      ContinuousOn f (closure Ω) → (∀ x ∈ Ω, DifferentiableAt ℝ f x) →
      (∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K) → (∀ x ∈ closure Ω, |f x| ≤ P) →
      ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, |f x - f y| ≤ max (K * C) (2 * P / δ0) * dist x y := by
  obtain ⟨A, δ0, hA0, hδ00, hshift⟩ := exists_frontier_shift hΩ
  refine ⟨2 * A + 1, δ0, by positivity, hδ00, fun f K P hf hfd hK hP x hx y hy => ?_⟩
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hP x (frontier_subset_closure hx))
  set δ := dist x y with hδ
  rcases lt_or_ge δ δ0 with hδs | hδl
  swap
  · have hx' := hP x (frontier_subset_closure hx)
    have hy' := hP y (frontier_subset_closure hy)
    calc |f x - f y| ≤ |f x| + |f y| := abs_sub _ _
      _ ≤ 2 * P / δ0 * δ0 := by
        rw [div_mul_cancel₀ _ hδ00.ne']; linarith
      _ ≤ 2 * P / δ0 * δ := by gcongr
      _ ≤ max (K * (2 * A + 1)) (2 * P / δ0) * δ := by gcongr; exact le_max_right _ _
  rcases eq_or_lt_of_le (dist_nonneg : 0 ≤ δ) with h0 | hδp
  · have : x = y := dist_eq_zero.1 h0.symm
    subst this
    simp [hδ]
  obtain ⟨v, hv1, hxs, hys, hseg⟩ := hshift x hx y hy hδp hδs
  set t := A * δ with ht
  have ht0 : 0 < t := by positivity
  have e1 := abs_sub_le_of_mem_closure hf hfd hK ht0.le (frontier_subset_closure hx) hxs
  have e2 := abs_sub_le_of_mem_closure hf hfd hK ht0.le (frontier_subset_closure hy) hys
  rw [hv1, mul_one] at e1 e2
  have e3 := (convex_segment (x + t • v) (y + t • v)).norm_image_sub_le_of_norm_fderiv_le
    (fun z hz => hfd z (hseg hz)) (fun z hz => hK z (hseg hz)) (left_mem_segment ℝ _ _)
    (right_mem_segment ℝ _ _)
  have hyx : ‖y + t • v - (x + t • v)‖ = δ := by
    rw [add_sub_add_right_eq_sub, ← dist_eq_norm, dist_comm]
  rw [hyx, Real.norm_eq_abs] at e3
  have hK2 : K * (2 * A + 1) * δ ≤ max (K * (2 * A + 1)) (2 * P / δ0) * δ := by
    gcongr; exact le_max_left _ _
  have hKt : K * t = K * A * δ := by rw [ht]; ring
  rw [abs_le] at e1 e2 e3 ⊢
  constructor
  · linarith [e1.1, e2.2, e3.1]
  · linarith [e1.2, e2.1, e3.2]

/-- **Uniform Lipschitz bound in `Ω`** (quasiconvexity of `Ω̄`): there are `C, δ₀ > 0` depending
only on `Ω` such that `|f x − f y| ≤ max K (max (K C) (2P/δ₀)) |x − y|` for `x, y ∈ Ω`, for every
`f` continuous on `Ω̄`, differentiable in `Ω` with `|Df| ≤ K` there, and `|f| ≤ P` on `Ω̄`. The
segment `[x, y]` is cut at its first exit and last entry, both on `∂Ω`. -/
theorem exists_abs_sub_le_of_mem {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ C δ0 : ℝ, 0 < C ∧ 0 < δ0 ∧ ∀ (f : EuclideanSpace ℝ (Fin N) → ℝ) (K P : ℝ),
      ContinuousOn f (closure Ω) → (∀ x ∈ Ω, DifferentiableAt ℝ f x) →
      (∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ K) → (∀ x ∈ closure Ω, |f x| ≤ P) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, |f x - f y| ≤ max K (max (K * C) (2 * P / δ0)) * dist x y := by
  obtain ⟨C, δ0, hC, hδ0, hfr⟩ := exists_abs_sub_le_frontier hΩ
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.1 hΩ).1.isOpen
  refine ⟨C, δ0, hC, hδ0, fun f K P hf hfd hK hP x hx y hy => ?_⟩
  set Λ := max K (max (K * C) (2 * P / δ0)) with hΛ
  have hKΛ : K ≤ Λ := le_max_left _ _
  have hLΛ : max (K * C) (2 * P / δ0) ≤ Λ := le_max_right _ _
  set g : ℝ → EuclideanSpace ℝ (Fin N) := fun s => x + s • (y - x) with hg
  have hgc : Continuous g := by fun_prop
  set T := Icc (0 : ℝ) 1 ∩ g ⁻¹' Ωᶜ with hT
  have hTc : IsClosed T := isClosed_Icc.inter (hΩo.isClosed_compl.preimage hgc)
  have hdist : dist x y = ‖y - x‖ := by rw [dist_comm, dist_eq_norm]
  have hn0 := norm_nonneg (y - x)
  rcases T.eq_empty_or_nonempty with he | hne
  · have hseg : segment ℝ x y ⊆ Ω := by
      rw [segment_eq_image']
      rintro _ ⟨s, hs, rfl⟩
      by_contra hc
      have : s ∈ T := ⟨hs, hc⟩
      rw [he] at this
      exact this
    have e := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => hfd z (hseg hz)) (fun z hz => hK z (hseg hz)) (left_mem_segment ℝ _ _)
      (right_mem_segment ℝ _ _)
    rw [Real.norm_eq_abs, abs_sub_comm, ← hdist] at e
    exact e.trans (mul_le_mul_of_nonneg_right hKΛ dist_nonneg)
  have hbdd : BddBelow T := ⟨0, fun s hs => hs.1.1⟩
  have hbdd' : BddAbove T := ⟨1, fun s hs => hs.1.2⟩
  set a := sInf T with ha
  set b := sSup T with hb
  have haT : a ∈ T := hTc.csInf_mem hne hbdd
  have hbT : b ∈ T := hTc.csSup_mem hne hbdd'
  have hab : a ≤ b := csInf_le hbdd hbT
  have h0T : (0 : ℝ) ∉ T := fun h => h.2 (by simpa [hg] using hx)
  have h1T : (1 : ℝ) ∉ T := fun h => h.2 (by simpa [hg] using hy)
  have ha0 : 0 < a := lt_of_le_of_ne haT.1.1 fun h => h0T (h ▸ haT)
  have hb1 : b < 1 := lt_of_le_of_ne hbT.1.2 fun h => h1T (h ▸ hbT)
  have hlow : ∀ s ∈ Ico 0 a, g s ∈ Ω := fun s hs => by
    by_contra hc
    exact notMem_of_lt_csInf hs.2 hbdd ⟨⟨hs.1, by linarith [hs.2, hbT.1.2]⟩, hc⟩
  have hup : ∀ s ∈ Ioc b 1, g s ∈ Ω := fun s hs => by
    by_contra hc
    exact notMem_of_csSup_lt hs.1 hbdd' ⟨⟨by linarith [hs.1, haT.1.1], hs.2⟩, hc⟩
  have hpcl : g a ∈ closure Ω := map_mem_closure hgc
    (by rw [closure_Ico ha0.ne]; exact right_mem_Icc.2 ha0.le) hlow
  have hqcl : g b ∈ closure Ω := map_mem_closure hgc
    (by rw [closure_Ioc hb1.ne]; exact left_mem_Icc.2 hb1.le) hup
  have hpf : g a ∈ frontier Ω := by rw [hΩo.frontier_eq]; exact ⟨hpcl, haT.2⟩
  have hqf : g b ∈ frontier Ω := by rw [hΩo.frontier_eq]; exact ⟨hqcl, hbT.2⟩
  have e1 := abs_sub_le_of_mem_closure hf hfd hK zero_le_one hpcl (v := x - g a)
    fun τ hτ => by
      have := hlow ((1 - τ) * a) ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
      convert this using 1
      simp only [hg]
      module
  have e2 := abs_sub_le_of_mem_closure hf hfd hK zero_le_one hqcl (v := y - g b)
    fun τ hτ => by
      have := hup (b + τ * (1 - b)) ⟨by nlinarith [hτ.1], by nlinarith [hτ.2]⟩
      convert this using 1
      simp only [hg]
      module
  have e3 := hfr f K P hf hfd hK hP _ hpf _ hqf
  have n1 : ‖x - g a‖ = a * ‖y - x‖ := by
    have : x - g a = (-a) • (y - x) := by simp only [hg]; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
  have n2 : ‖y - g b‖ = (1 - b) * ‖y - x‖ := by
    have : y - g b = (1 - b) • (y - x) := by simp only [hg]; module
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
  have n3 : dist (g a) (g b) = (b - a) * ‖y - x‖ := by
    have : g a - g b = (a - b) • (y - x) := by simp only [hg]; module
    rw [dist_eq_norm, this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    ring
  simp only [one_smul, add_sub_cancel, mul_one] at e1 e2
  rw [n1] at e1
  rw [n2] at e2
  rw [n3] at e3
  have t1 : K * (a * ‖y - x‖) ≤ Λ * (a * ‖y - x‖) :=
    mul_le_mul_of_nonneg_right hKΛ (by positivity)
  have t2 : max (K * C) (2 * P / δ0) * ((b - a) * ‖y - x‖) ≤ Λ * ((b - a) * ‖y - x‖) :=
    mul_le_mul_of_nonneg_right hLΛ (mul_nonneg (by linarith) hn0)
  have t3 : K * ((1 - b) * ‖y - x‖) ≤ Λ * ((1 - b) * ‖y - x‖) :=
    mul_le_mul_of_nonneg_right hKΛ (mul_nonneg (by linarith) hn0)
  have hsum : Λ * (a * ‖y - x‖) + Λ * ((b - a) * ‖y - x‖) + Λ * ((1 - b) * ‖y - x‖) =
      Λ * ‖y - x‖ := by ring
  rw [hdist]
  calc |f x - f y| ≤ |f x - f (g a)| + |f (g a) - f (g b)| + |f (g b) - f y| := by
        linarith [abs_sub_le (f x) (f (g a)) (f y), abs_sub_le (f (g a)) (f (g b)) (f y)]
    _ ≤ Λ * ‖y - x‖ := by
        rw [abs_sub_comm (f (g b))]
        linarith

/-- **Hölder continuity of a `C¹` time-periodic function on `Ω̄ × ℝ`** (product metric), for
every exponent `0 < α ≤ 1`. -/
theorem holderOnWith_of_contDiffOn {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hm : ContDiffOn ℝ 1 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t)) {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α ≤ 1) : ∃ K : ℝ≥0, HolderOnWith K α m (closure Ω ×ˢ Set.univ) := by
  have hΩs := (isSmoothConnectedDomain_iff.1 hΩ).1
  obtain ⟨x₀, hx₀⟩ := (isSmoothConnectedDomain_iff.1 hΩ).2.nonempty
  have hΩo : IsOpen Ω := hΩs.isOpen
  set S := closure Ω ×ˢ (Set.univ : Set ℝ) with hS
  have hmc : ContinuousOn m S := hm.continuousOn
  have hcpt : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) :=
    hΩs.isBounded.isCompact_closure.prod isCompact_Icc
  have hKS : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ S := prod_mono le_rfl (subset_univ _)
  have hint : ∀ x ∈ closure Ω, ∀ (n : ℤ) (t : ℝ), m (x, t + n) = m (x, t) := by
    intro x hx n t
    have hp : Function.Periodic (fun s => m (x, s)) 1 := fun s => hmper x hx s
    simpa using (hp.int_mul n) t
  have hred : ∀ t : ℝ, t - ⌊t⌋ ∈ Icc (0 : ℝ) 1 := fun t => by
    rw [Int.self_sub_floor]
    exact ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  -- bound on `m`
  obtain ⟨P, hP⟩ := hcpt.exists_bound_of_continuousOn (hmc.mono hKS)
  have hPS : ∀ p ∈ S, |m p| ≤ P := by
    rintro ⟨x, t⟩ ⟨hx, -⟩
    have := hP (x, t - ⌊t⌋) ⟨hx, hred t⟩
    rw [Real.norm_eq_abs] at this
    have e := hint x hx ⌊t⌋ (t - ⌊t⌋)
    rw [sub_add_cancel] at e
    rwa [e]
  have hP0 : 0 ≤ P := (abs_nonneg _).trans (hPS (x₀, 0) ⟨subset_closure hx₀, mem_univ _⟩)
  -- bound on `Dm` in `Ω × ℝ`
  have hopen : ∀ x ∈ Ω, ∀ t : ℝ, S ∈ 𝓝 (x, t) := fun x hx t =>
    mem_of_superset ((hΩo.prod isOpen_univ).mem_nhds ⟨hx, mem_univ t⟩)
      (prod_mono subset_closure le_rfl)
  have hdiff : ∀ x ∈ Ω, ∀ t : ℝ, DifferentiableAt ℝ m (x, t) := fun x hx t =>
    (hm.differentiableOn one_ne_zero _ ⟨subset_closure hx, mem_univ t⟩).differentiableAt
      (hopen x hx t)
  have hfc : ContinuousOn (fderivWithin ℝ m S) S :=
    hm.continuousOn_fderivWithin (uniqueDiffOn_closure_prod_univ hΩ) le_rfl
  obtain ⟨K, hK⟩ := hcpt.exists_bound_of_continuousOn (hfc.mono hKS)
  have hKS' : ∀ x ∈ Ω, ∀ t : ℝ, ‖fderiv ℝ m (x, t)‖ ≤ K := by
    intro x hx t
    set n := ⌊t⌋
    have hev : (fun z => m (z + ((0 : EuclideanSpace ℝ (Fin N)), (n : ℝ)))) =ᶠ[𝓝 (x, t - n)]
        m := by
      filter_upwards [(hΩo.prod isOpen_univ).mem_nhds
        (show (x, t - n) ∈ Ω ×ˢ (univ : Set ℝ) from ⟨hx, mem_univ _⟩)] with z hz
      obtain ⟨z1, z2⟩ := z
      simpa using hint z1 (subset_closure hz.1) n z2
    have e : fderiv ℝ m (x, t) = fderiv ℝ m (x, t - n) := by
      rw [← hev.fderiv_eq, fderiv_comp_add_right]
      congr 1
      ext <;> simp
    rw [e, ← fderivWithin_of_mem_nhds (hopen x hx _)]
    exact hK _ ⟨subset_closure hx, hred t⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hKS' x₀ hx₀ 0)
  -- Lipschitz in `x`, uniformly in `t`
  obtain ⟨C, δ0, hC, hδ0, hlip⟩ := exists_abs_sub_le_of_mem hΩ
  set Lx := max K (max (K * C) (2 * P / δ0)) with hLx
  have hLx0 : 0 ≤ Lx := hK0.trans (le_max_left _ _)
  have hxdir : ∀ t : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, |m (x, t) - m (y, t)| ≤ Lx * dist x y := by
    intro t
    refine hlip (fun y => m (y, t)) K P
      (hmc.comp (Continuous.continuousOn (by fun_prop)) fun x hx => ⟨hx, mem_univ _⟩)
      (fun x hx => (hdiff x hx t).comp x (differentiableAt_id.prodMk (differentiableAt_const t)))
      (fun x hx => ?_) (fun x hx => hPS (x, t) ⟨hx, mem_univ _⟩)
    have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin N) => (y, t))
        ((ContinuousLinearMap.id ℝ _).prod 0) x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    rw [show (fun y => m (y, t)) = m ∘ (fun y => (y, t)) from rfl,
      ((hdiff x hx t).hasFDerivAt.comp x h1).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hK0 fun v => ?_
    have hv : ((fderiv ℝ m (x, t)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) v =
        fderiv ℝ m (x, t) (v, 0) := rfl
    rw [hv]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have hn : ‖((v, (0 : ℝ)) : EuclideanSpace ℝ (Fin N) × ℝ)‖ = ‖v‖ := by simp [Prod.norm_def]
    rw [hn]
    exact mul_le_mul_of_nonneg_right (hKS' x hx t) (norm_nonneg _)
  -- Lipschitz in `t`
  have htdir : ∀ x ∈ Ω, ∀ s t : ℝ, |m (x, s) - m (x, t)| ≤ K * dist s t := by
    intro x hx s t
    have hconv : Convex ℝ ({x} ×ˢ (univ : Set ℝ)) := (convex_singleton x).prod convex_univ
    have e := hconv.norm_image_sub_le_of_norm_fderiv_le (f := m)
      (fun z hz => by
        obtain ⟨z1, z2⟩ := z
        obtain ⟨h1, -⟩ := hz
        rw [mem_singleton_iff] at h1
        subst h1
        exact hdiff _ hx z2)
      (fun z hz => by
        obtain ⟨z1, z2⟩ := z
        obtain ⟨h1, -⟩ := hz
        rw [mem_singleton_iff] at h1
        subst h1
        exact hKS' _ hx z2)
      (show (x, t) ∈ ({x} ×ˢ (univ : Set ℝ)) from ⟨rfl, mem_univ _⟩)
      (show (x, s) ∈ ({x} ×ˢ (univ : Set ℝ)) from ⟨rfl, mem_univ _⟩)
    rw [Real.norm_eq_abs, ← dist_eq_norm, Prod.dist_eq, dist_self,
      max_eq_right dist_nonneg] at e
    exact e
  -- Lipschitz on `Ω × ℝ`, then on `Ω̄ × ℝ`
  set Λ := K + Lx with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hcomb : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ s t : ℝ,
      dist (m (x, s)) (m (y, t)) ≤ Λ * dist (x, s) (y, t) := by
    intro x hx y hy s t
    rw [Real.dist_eq, Prod.dist_eq]
    have h1 := htdir x hx s t
    have h2 := hxdir t x hx y hy
    have h3 : K * dist s t ≤ K * max (dist x y) (dist s t) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hK0
    have h4 : Lx * dist x y ≤ Lx * max (dist x y) (dist s t) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hLx0
    calc |m (x, s) - m (y, t)| ≤ |m (x, s) - m (x, t)| + |m (x, t) - m (y, t)| :=
          abs_sub_le _ _ _
      _ ≤ Λ * max (dist x y) (dist s t) := by rw [hΛ]; linarith
  have hlipS : ∀ p ∈ S, ∀ q ∈ S, dist (m p) (m q) ≤ Λ * dist p q := by
    intro p hp q hq
    set W := (Ω ×ˢ (univ : Set ℝ)) ×ˢ (Ω ×ˢ (univ : Set ℝ)) with hW
    have hcl : (p, q) ∈ closure W := by
      rw [hW, closure_prod_eq, closure_prod_eq, closure_univ]
      exact ⟨hp, hq⟩
    have hWS : W ⊆ S ×ˢ S :=
      prod_mono (prod_mono subset_closure le_rfl) (prod_mono subset_closure le_rfl)
    have hF : ContinuousOn (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) ×
        (EuclideanSpace ℝ (Fin N) × ℝ) => dist (m z.1) (m z.2)) (S ×ˢ S) :=
      continuous_dist.comp_continuousOn (ContinuousOn.prodMk
        (hmc.comp continuousOn_fst mapsTo_fst_prod) (hmc.comp continuousOn_snd mapsTo_snd_prod))
    have hG : Continuous (fun z : (EuclideanSpace ℝ (Fin N) × ℝ) ×
        (EuclideanSpace ℝ (Fin N) × ℝ) => Λ * dist z.1 z.2) := by fun_prop
    refine ContinuousWithinAt.closure_le (f := fun z => dist (m z.1) (m z.2))
      (g := fun z => Λ * dist z.1 z.2) hcl ((hF _ ⟨hp, hq⟩).mono hWS)
      hG.continuousWithinAt ?_
    rintro ⟨⟨x, s⟩, ⟨y, t⟩⟩ ⟨⟨hx, -⟩, ⟨hy, -⟩⟩
    exact hcomb x hx y hy s t
  have hL : LipschitzOnWith (Real.toNNReal Λ) m S :=
    LipschitzOnWith.of_dist_le_mul fun p hp q hq => by
      rw [Real.coe_toNNReal _ hΛ0]
      exact hlipS p hp q hq
  have h0 : HolderOnWith (Real.toNNReal (2 * P)) 0 m S := by
    intro p hp q hq
    rw [NNReal.coe_zero, ENNReal.rpow_zero, mul_one]
    have e : ((Real.toNNReal (2 * P) : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal (2 * P) := rfl
    rw [e, edist_le_ofReal (by linarith), Real.dist_eq]
    linarith [abs_sub (m p) (m q), hPS p hp, hPS q hq]
  exact ⟨_, h0.of_le_of_le hL.holderOnWith hα.le hα1⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

end
