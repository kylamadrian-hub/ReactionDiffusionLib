/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.EllipticPDE.RegularDomains
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.DefiningFunction

/-!
# Lipschitz bounds from gradient bounds on a smooth domain

On a smooth bounded domain `Ω`, a function with `‖D f‖ ≤ L` in `Ω`, continuous on `Ω̄` with
`|f| ≤ B`, satisfies `|f(x) − f(y)| ≤ K (L + B) |x − y|` on `Ω̄`, with `K` depending only on `Ω`.
Used for the moduli of continuity, uniform in time, of the boundary coefficients in the Harnack
part of Lam–Lou, Theorem 4.2.2 (the coefficients are `C^{1+β}` in `x`, which gives `‖D f‖ ≤ L`
but no direct modulus of `f` on `∂Ω`).

Route: near a boundary point `x₀`, a local `C²` defining function (`Ω = {φ > 0}` near `x₀`,
`ObliqueProblem.exists_local_definingFunction`) gives a uniform cone condition: `x + v ∈ Ω` for
`x ∈ Ω` near `x₀` and `v` in a fixed cone around the inward direction `ν` (`exists_cone`). Two
points `x, y` near `x₀` are joined in `Ω` by the polygon `x → x + 4dν → y + 4dν → y`
(`d = |x − y|`) of length `9d` (`norm_sub_le_of_cone`). A Lebesgue number of the cover of the
compact set `Ω̄` by such balls and by balls inside `Ω` gives `exists_delta_norm_sub_le`; the
closure and the far range `|x − y| ≥ δ` give `exists_norm_sub_le_closure`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Metric Set TauCeti.PDE
open scoped RealInnerProductSpace NNReal

variable {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Mean value inequality on a segment contained in `Ω`. -/
theorem norm_sub_le_of_segment_subset {Ω : Set E} {f : E → F} {L : ℝ}
    (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x) (hL : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ L) {x y : E}
    (hs : segment ℝ x y ⊆ Ω) : ‖f y - f x‖ ≤ L * ‖y - x‖ :=
  (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le (fun z hz => hf z (hs hz))
    (fun z hz => hL z (hs hz)) (left_mem_segment ℝ x y) (right_mem_segment ℝ x y)

/-- The cone `{v : ‖v‖ ≤ 2⟪ν, v⟫, ‖v‖ ≤ R}` is convex: a segment between two of its translates
by `x` lies in `Ω` if every translate does. -/
theorem segment_add_subset {Ω : Set E} {x ν : E} {R : ℝ}
    (hcone : ∀ v : E, ‖v‖ ≤ 2 * ⟪ν, v⟫ → ‖v‖ ≤ R → x + v ∈ Ω) {v w : E}
    (hv : ‖v‖ ≤ 2 * ⟪ν, v⟫) (hvR : ‖v‖ ≤ R) (hw : ‖w‖ ≤ 2 * ⟪ν, w⟫) (hwR : ‖w‖ ≤ R) :
    segment ℝ (x + v) (x + w) ⊆ Ω := by
  rintro z ⟨a, b, ha, hb, hab, rfl⟩
  have hz : a • (x + v) + b • (x + w) = x + (a • v + b • w) := by
    have : a • (x + v) + b • (x + w) = (a + b) • x + (a • v + b • w) := by module
    rw [this, hab, one_smul]
  rw [hz]
  have hnorm : ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ :=
    (norm_add_le _ _).trans (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg hb])
  refine hcone _ ?_ ?_
  · calc ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := hnorm
      _ ≤ a * (2 * ⟪ν, v⟫) + b * (2 * ⟪ν, w⟫) := by gcongr
      _ = 2 * ⟪ν, a • v + b • w⟫ := by
        rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]; ring
  · calc ‖a • v + b • w‖ ≤ a * ‖v‖ + b * ‖w‖ := hnorm
      _ ≤ a * R + b * R := by gcongr
      _ = R := by rw [← add_mul, hab, one_mul]

/-- **Polygon estimate under a cone condition.** If `x + v ∈ Ω` for all `x ∈ Ω ∩ B(x₀, r)` and
all `v` in the cone `‖v‖ ≤ 2⟪ν, v⟫`, `‖v‖ ≤ 10r` (`ν` a unit vector), then
`‖f y − f x‖ ≤ 9 L ‖y − x‖` on `Ω ∩ B(x₀, r)` for `‖D f‖ ≤ L` in `Ω`. -/
theorem norm_sub_le_of_cone {Ω : Set E} {x₀ ν : E} {r : ℝ} (hν : ‖ν‖ = 1)
    (hcone : ∀ x ∈ Ω ∩ ball x₀ r, ∀ v : E, ‖v‖ ≤ 2 * ⟪ν, v⟫ → ‖v‖ ≤ 10 * r → x + v ∈ Ω)
    {f : E → F} {L : ℝ} (hf : ∀ x ∈ Ω, DifferentiableAt ℝ f x)
    (hL : ∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ L) {x y : E} (hx : x ∈ Ω ∩ ball x₀ r)
    (hy : y ∈ Ω ∩ ball x₀ r) : ‖f y - f x‖ ≤ 9 * L * ‖y - x‖ := by
  set d := ‖y - x‖ with hd
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd2 : d < 2 * r := by
    have h1 := mem_ball.1 hx.2
    have h2 := mem_ball.1 hy.2
    rw [hd, ← dist_eq_norm]
    calc dist y x ≤ dist y x₀ + dist x x₀ := dist_triangle_right _ _ _
      _ < r + r := add_lt_add h2 h1
      _ = 2 * r := by ring
  set e : E := (4 * d) • ν with he_def
  have he : ‖e‖ = 4 * d := by
    rw [he_def, norm_smul, hν, mul_one, Real.norm_of_nonneg (by positivity)]
  have hie : ⟪ν, e⟫ = 4 * d := by
    rw [he_def, real_inner_smul_right, real_inner_self_eq_norm_sq, hν]; ring
  have h0 : ‖(0 : E)‖ ≤ 2 * ⟪ν, (0 : E)⟫ := by simp
  have h0R : ‖(0 : E)‖ ≤ 10 * r := by rw [norm_zero]; linarith
  have hecone : ‖e‖ ≤ 2 * ⟪ν, e⟫ := by rw [he, hie]; linarith
  have heR : ‖e‖ ≤ 10 * r := by rw [he]; linarith
  set w : E := (y - x) + e with hw_def
  have hw1 : ‖w‖ ≤ 5 * d := (norm_add_le _ _).trans (by rw [he]; linarith)
  have hw2 : 3 * d ≤ ⟪ν, w⟫ := by
    rw [hw_def, inner_add_right, hie]
    have h := abs_real_inner_le_norm ν (y - x)
    rw [hν, one_mul] at h
    linarith [neg_abs_le ⟪ν, y - x⟫]
  have s1 : segment ℝ (x + 0) (x + e) ⊆ Ω := segment_add_subset (hcone x hx) h0 h0R hecone heR
  have s2 : segment ℝ (x + e) (x + w) ⊆ Ω :=
    segment_add_subset (hcone x hx) hecone heR (by linarith) (by linarith)
  have s3 : segment ℝ (y + 0) (y + e) ⊆ Ω := segment_add_subset (hcone y hy) h0 h0R hecone heR
  have m1 := norm_sub_le_of_segment_subset hf hL s1
  have m2 := norm_sub_le_of_segment_subset hf hL s2
  have m3 := norm_sub_le_of_segment_subset hf hL s3
  have hxw : x + w = y + e := by rw [hw_def]; abel
  have hyx : y + e - (x + e) = y - x := by abel
  rw [add_zero, add_sub_cancel_left] at m1 m3
  rw [hxw, hyx] at m2
  calc ‖f y - f x‖ = ‖(f (x + e) - f x) + (f (y + e) - f (x + e)) - (f (y + e) - f y)‖ := by
        congr 1; abel
    _ ≤ ‖f (x + e) - f x‖ + ‖f (y + e) - f (x + e)‖ + ‖f (y + e) - f y‖ :=
        (norm_sub_le _ _).trans (by gcongr; exact norm_add_le _ _)
    _ ≤ L * ‖e‖ + L * d + L * ‖e‖ := by gcongr
    _ = 9 * L * d := by rw [he]; ring

/-- **Uniform cone condition near a boundary point** of a `C^{2,α}` domain. -/
theorem exists_cone (hn : 0 < n) {Ω : Set E} {α : ℝ≥0} (hΩ : IsC2AlphaDomain hn Ω α) {x₀ : E}
    (hx₀ : x₀ ∈ frontier Ω) :
    ∃ r > 0, ∃ ν : E, ‖ν‖ = 1 ∧
      ∀ x ∈ Ω ∩ ball x₀ r, ∀ v : E, ‖v‖ ≤ 2 * ⟪ν, v⟫ → ‖v‖ ≤ 10 * r → x + v ∈ Ω := by
  obtain ⟨ρ, M, hρ, hM, φ, hφ, hgrad, hbd, -, hΩeq, -⟩ :=
    ObliqueProblem.exists_local_definingFunction hΩ hx₀
  set G := fderiv ℝ φ x₀ with hG_def
  have hG1 : 1 ≤ ‖G‖ := hgrad x₀ (mem_ball_self hρ)
  set g : E := (InnerProductSpace.toDual ℝ E).symm G with hg_def
  have hg : ∀ v, G v = ⟪g, v⟫ := fun v => by
    rw [hg_def, InnerProductSpace.toDual_symm_apply]
  have hgn : ‖g‖ = ‖G‖ := by rw [hg_def, LinearIsometryEquiv.norm_map]
  have hgpos : 0 < ‖g‖ := by linarith
  set ν : E := ‖g‖⁻¹ • g with hν_def
  have hν : ‖ν‖ = 1 := by
    rw [hν_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hgpos.ne']
  have hgν : ∀ v, ⟪g, v⟫ = ‖g‖ * ⟪ν, v⟫ := fun v => by
    rw [hν_def, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hgpos.ne', one_mul]
  set r : ℝ := min (2 * ρ) (1 / (2 * M)) / 12 with hr_def
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 2 * ρ / 12 := by
    rw [hr_def]; gcongr; exact min_le_left _ _
  have hr2 : r ≤ 1 / (2 * M) / 12 := by
    rw [hr_def]; gcongr; exact min_le_right _ _
  have h11 : 11 * r < 2 * ρ := by linarith
  have h11M : M * (11 * r) ≤ 1 / 2 := by
    have : M * r ≤ 1 / 24 := by
      calc M * r ≤ M * (1 / (2 * M) / 12) := by gcongr
        _ = 1 / 24 := by field_simp; ring
    linarith
  refine ⟨r, hr, ν, hν, fun x hx v hv hvR => ?_⟩
  have hxB : x ∈ ball x₀ (2 * ρ) := ball_subset_ball (by linarith) hx.2
  have hφx : 0 < φ x := by
    have : x ∈ Ω ∩ ball x₀ (2 * ρ) := ⟨hx.1, hxB⟩
    rw [hΩeq] at this
    exact this.2
  -- `D φ` is `M`-Lipschitz on `B(x₀, 2ρ)`
  have hφ1 : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by norm_num)
  have hDφ : ∀ z ∈ ball x₀ (2 * ρ), ‖fderiv ℝ φ z - G‖ ≤ M * ‖z - x₀‖ := by
    intro z hz
    refine (convex_ball x₀ (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ => (hφ1.differentiable one_ne_zero) w) (fun w hw => ?_)
      (mem_ball_self (by positivity)) hz
    have h := hbd 2 le_rfl w hw
    rwa [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one] at h
  -- along the segment `[x, x + v] ⊆ B(x₀, 11r)`, `φ − G` moves by at most `11 r M ‖v‖`
  have hxv : x + v ∈ ball x₀ (11 * r) := by
    rw [mem_ball, dist_eq_norm]
    have h1 : ‖x - x₀‖ < r := by rw [← dist_eq_norm]; exact hx.2
    calc ‖x + v - x₀‖ = ‖(x - x₀) + v‖ := by congr 1; abel
      _ ≤ ‖x - x₀‖ + ‖v‖ := norm_add_le _ _
      _ < 11 * r := by linarith
  have hx11 : x ∈ ball x₀ (11 * r) := ball_subset_ball (by linarith) hx.2
  have hsub : ball x₀ (11 * r) ⊆ ball x₀ (2 * ρ) := ball_subset_ball h11.le
  have hmv : ‖(φ (x + v) - G (x + v)) - (φ x - G x)‖ ≤ M * (11 * r) * ‖x + v - x‖ := by
    refine (convex_ball x₀ (11 * r)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z => φ z - G z)
      (f' := fun z => fderiv ℝ φ z - G) (fun z _ => ?_) (fun z hz => ?_) hx11 hxv
    · exact (((hφ.differentiable (by norm_num)) z).hasFDerivAt.sub
        G.hasFDerivAt).hasFDerivWithinAt
    · refine (hDφ z (hsub hz)).trans ?_
      have : ‖z - x₀‖ ≤ 11 * r := by rw [← dist_eq_norm]; exact (mem_ball.1 hz).le
      gcongr
  rw [add_sub_cancel_left] at hmv
  have hGv : ‖v‖ / 2 ≤ G v := by
    rw [hg, hgν]
    have h0 : 0 ≤ ⟪ν, v⟫ := by linarith [norm_nonneg v]
    nlinarith
  have hlow : φ x ≤ φ (x + v) := by
    set q := φ (x + v) - G (x + v) - (φ x - G x) with hq
    have h : -‖q‖ ≤ q := by rw [Real.norm_eq_abs]; exact neg_abs_le q
    have hq' : q = φ (x + v) - φ x - G v := by rw [hq, map_add]; ring
    have : M * (11 * r) * ‖v‖ ≤ ‖v‖ / 2 := by
      have := mul_le_mul_of_nonneg_right h11M (norm_nonneg v)
      linarith
    linarith
  have hmem : x + v ∈ Ω ∩ ball x₀ (2 * ρ) := by
    rw [hΩeq]
    exact ⟨hsub hxv, hφx.trans_le hlow⟩
  exact hmem.1

/-- **Local Lipschitz bound, uniform scale.** On a smooth bounded connected domain there is
`δ > 0` such that `‖f x − f y‖ ≤ 9 L |x − y|` for `x, y ∈ Ω`, `|x − y| < δ`, whenever `f` is
differentiable in `Ω` with `‖D f‖ ≤ L`. -/
theorem exists_delta_norm_sub_le {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ δ > 0, ∀ (f : E → F) (L : ℝ), (∀ x ∈ Ω, DifferentiableAt ℝ f x) →
      (∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ L) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, dist x y < δ → ‖f x - f y‖ ≤ 9 * L * dist x y := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, one_pos, fun f L _ hL x hx y _ _ => ?_⟩
    have hxy : x = y := PiLp.ext fun i => i.elim0
    subst hxy
    have : 0 ≤ L := (norm_nonneg _).trans (hL x hx)
    simp
  have hC2 := Comparison.isC2AlphaDomain_of_smooth hΩ hn
  have hgood : ∀ z ∈ closure Ω, ∃ r > 0, ∀ (f : E → F) (L : ℝ),
      (∀ x ∈ Ω, DifferentiableAt ℝ f x) → (∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ L) →
      ∀ x ∈ Ω ∩ ball z r, ∀ y ∈ Ω ∩ ball z r, ‖f y - f x‖ ≤ 9 * L * ‖y - x‖ := by
    intro z hz
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩo z hzΩ
      refine ⟨r, hr, fun f L hf hL x hx y hy => ?_⟩
      have hs : segment ℝ x y ⊆ Ω := ((convex_ball z r).segment_subset hx.2 hy.2).trans hball
      have h := norm_sub_le_of_segment_subset hf hL hs
      have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x hx.1)
      nlinarith [norm_nonneg (y - x)]
    · have hzf : z ∈ frontier Ω := by
        rw [hΩo.frontier_eq]; exact ⟨hz, hzΩ⟩
      obtain ⟨r, hr, ν, hν, hcone⟩ := exists_cone hn hC2 hzf
      exact ⟨r, hr, fun f L hf hL x hx y hy => norm_sub_le_of_cone hν hcone hf hL hx hy⟩
  choose! r hr hgood' using hgood
  have hK : IsCompact (closure Ω) :=
    (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded.isCompact_closure
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK
    (c := fun i : closure Ω => ball (i : E) (r i)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  refine ⟨δ, hδ, fun f L hf hL x hx y hy hxy => ?_⟩
  obtain ⟨i, hi⟩ := hleb x (subset_closure hx)
  have hxi : x ∈ ball (i : E) (r i) := hi (mem_ball_self hδ)
  have hyi : y ∈ ball (i : E) (r i) := hi (by rw [mem_ball, dist_comm]; exact hxy)
  have h := hgood' i i.2 f L hf hL y ⟨hy, hyi⟩ x ⟨hx, hxi⟩
  rwa [dist_eq_norm]

/-- **Lipschitz bound on `Ω̄`.** On a smooth bounded connected domain there is `K ≥ 0` such that
`‖f x − f y‖ ≤ K (L + B) |x − y|` on `Ω̄` whenever `f` is differentiable in `Ω` with
`‖D f‖ ≤ L`, continuous on `Ω̄` and bounded by `B` there. -/
theorem exists_norm_sub_le_closure {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (f : E → F) (L B : ℝ), (∀ x ∈ Ω, DifferentiableAt ℝ f x) →
      (∀ x ∈ Ω, ‖fderiv ℝ f x‖ ≤ L) → ContinuousOn f (closure Ω) →
      (∀ x ∈ closure Ω, ‖f x‖ ≤ B) →
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ‖f x - f y‖ ≤ K * (L + B) * dist x y := by
  obtain ⟨δ, hδ, hloc⟩ := exists_delta_norm_sub_le (F := F) hΩ
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  refine ⟨9 + 2 / δ, by positivity, fun f L B hf hL hfc hB x hx y hy => ?_⟩
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL x₁ hx₁)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x₁ (subset_closure hx₁))
  have hd0 : 0 ≤ dist x y := dist_nonneg
  rcases lt_or_ge (dist x y) δ with hxy | hxy
  · -- near pairs: the bound of `exists_delta_norm_sub_le` passes to the closure
    set U : Set (E × E) := {p | dist p.1 p.2 < δ} with hU
    have hUo : IsOpen U := isOpen_lt (continuous_fst.dist continuous_snd) continuous_const
    have hmem : (x, y) ∈ closure (U ∩ Ω ×ˢ Ω) := by
      refine hUo.inter_closure ⟨hxy, ?_⟩
      rw [closure_prod_eq]
      exact ⟨hx, hy⟩
    have hcl : closure (U ∩ Ω ×ˢ Ω) ⊆ closure Ω ×ˢ closure Ω := by
      rw [← closure_prod_eq]
      exact closure_mono inter_subset_right
    have hc1 : ContinuousOn (fun p : E × E => ‖f p.1 - f p.2‖) (closure (U ∩ Ω ×ˢ Ω)) :=
      (((hfc.comp continuousOn_fst fun p hp => (hcl hp).1).sub
        (hfc.comp continuousOn_snd fun p hp => (hcl hp).2))).norm
    have hc2 : ContinuousOn (fun p : E × E => 9 * L * dist p.1 p.2) (closure (U ∩ Ω ×ˢ Ω)) :=
      (continuous_const.mul (continuous_fst.dist continuous_snd)).continuousOn
    have h := le_on_closure
      (fun p (hp : p ∈ U ∩ Ω ×ˢ Ω) => hloc f L hf hL p.1 hp.2.1 p.2 hp.2.2 hp.1) hc1 hc2 hmem
    calc ‖f x - f y‖ ≤ 9 * L * dist x y := h
      _ ≤ (9 + 2 / δ) * (L + B) * dist x y := by
        have : 0 ≤ 2 / δ := by positivity
        have : 9 * L ≤ (9 + 2 / δ) * (L + B) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hd0
  · -- far pairs: `‖f x − f y‖ ≤ 2B ≤ (2/δ) B |x − y|`
    have h1 : ‖f x - f y‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hB x hx, hB y hy])
    have h2 : 2 * B ≤ 2 / δ * B * dist x y := by
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hδ]
      nlinarith
    calc ‖f x - f y‖ ≤ 2 / δ * B * dist x y := h1.trans h2
      _ ≤ (9 + 2 / δ) * (L + B) * dist x y := by
        have : 0 ≤ 2 / δ := by positivity
        have : 2 / δ * B ≤ (9 + 2 / δ) * (L + B) := by nlinarith
        exact mul_le_mul_of_nonneg_right this hd0

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
