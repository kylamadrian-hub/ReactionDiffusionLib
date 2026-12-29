/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSLocal
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.HarnackChain
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution

/-!
# Interior Harnack inequality, uniform in the operator (internal)

The interior Harnack inequality `u(x, s) ≤ C₁ u(y, t)` for `x, y` in a compact `K ⊆ Ω`,
`s ≥ δ`, `t − s ≥ δ`, `t ≤ T`, for `N ≥ 1`, with `C₁` depending only on `Ω, K, δ, T`, an
ellipticity constant `λ` and a bound `Λ` of bounded measurable coefficients. The proof is the one
of `Internal.Ch01KS.lamlou_thm_1_2_5_i_pos` (Lam–Lou, Theorem 1.2.5, (1.17)): the local forward
Harnack inequality `local_harnack`, whose constants depend only on `(n, λ, Λ)`, chained along
`exists_harnack_chain`. This is the form used for Húska 2006, Proposition 3.7.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.harnack_meas`

## References

* J. Húska, *Harnack inequality and exponential separation for oblique derivative problems on
  Lipschitz domains*, J. Differential Equations 226 (2006), Proposition 3.7, p. 553.
* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.17), p. 11.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Topology

/-- One application of `local_harnack` inside `Ω × (0, T)`, for `t'' < T`, with bounded
measurable coefficients on `Ω × (0, T)`. -/
theorem harnack_step_meas {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {T lam Λ h₀ H r δ s' t'' : ℝ} {x' y' : EuclideanSpace ℝ (Fin n)}
    {a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n)}
    {c u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    (hloc : ∀ (ρ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) (s t T₁ : ℝ)
      (a : EuclideanSpace ℝ (Fin n) × ℝ → Matrix (Fin n) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin n) × ℝ → EuclideanSpace ℝ (Fin n))
      (c u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ),
      0 < ρ → ρ ≤ 1 → t < T₁ →
      (∀ X ∈ harnackDom x ρ s h₀ T₁, ∀ ξ : EuclideanSpace ℝ (Fin n),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) →
      (∀ X ∈ harnackDom x ρ s h₀ T₁, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i k, AEStronglyMeasurable (fun X => a X i k)
        (volume.restrict (harnackDom x ρ s h₀ T₁))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (harnackDom x ρ s h₀ T₁))) →
      AEStronglyMeasurable c (volume.restrict (harnackDom x ρ s h₀ T₁)) →
      LamLou.IsParabolicStrongSolution ((n : ℝ) + 1) (harnackDom x ρ s h₀ T₁) a b c
        (fun _ => 0) u →
      ContinuousOn u (harnackDom x ρ s h₀ T₁) → (∀ X ∈ harnackDom x ρ s h₀ T₁, 0 ≤ u X) →
      dist y x ≤ ρ → 9 / 2 * h₀ * ρ ^ 2 ≤ t - s → t - s ≤ 11 * h₀ * ρ ^ 2 →
      u (x, s) ≤ H * u (y, t))
    (hh₀ : 0 < h₀) (hr : 0 < r) (hr1 : r ≤ 1) (hrδ : r ^ 2 * (h₀ + 1) < δ)
    (hball : closedBall x' (r * (10 * √(n : ℝ) + 1)) ⊆ Ω)
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hW : ∀ Q' : Set (EuclideanSpace ℝ (Fin n) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        LamLou.IsParabolicStrongSolution ((n : ℝ) + 1) Q' a b c (fun _ => 0) u)
    (hpos : ∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X)
    (hs' : δ ≤ s') (ht'' : t'' < T) (hd : dist y' x' ≤ r) (h1 : 9 / 2 * h₀ * r ^ 2 ≤ t'' - s')
    (h2 : t'' - s' ≤ 11 * h₀ * r ^ 2) :
    u (x', s') ≤ H * u (y', t'') := by
  set T₁ : ℝ := (t'' + T) / 2 with hT₁
  set D := harnackDom x' r s' h₀ T₁ with hDdef
  have hDo : IsOpen D := isOpen_ball.prod isOpen_Ioo
  have hκ : 0 < r * (10 * √(n : ℝ) + 1) := by positivity
  have hr2 : 0 < r ^ 2 := by positivity
  have hlow : 0 < s' - r ^ 2 * (h₀ + 1) := by nlinarith
  have hcl : closure D = closedBall x' (r * (10 * √(n : ℝ) + 1)) ×ˢ
      Icc (s' - r ^ 2 * (h₀ + 1)) T₁ := by
    rw [hDdef, harnackDom, closure_prod_eq, closure_ball _ hκ.ne', closure_Ioo]
    have : 0 < h₀ * r ^ 2 := by positivity
    linarith
  have hDsub : closure D ⊆ Ω ×ˢ Ioo 0 T := by
    rw [hcl]
    refine Set.prod_mono hball fun τ hτ => ⟨by linarith [hτ.1], ?_⟩
    have := hτ.2; linarith
  have hDc : IsCompact (closure D) := by
    rw [hcl]; exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hD0 : D ⊆ Ω ×ˢ Ioo 0 T := subset_closure.trans hDsub
  have hD1 : D ⊆ Ω ×ˢ Ioc 0 T := fun X hX => by
    have := hD0 hX; exact ⟨this.1, this.2.1, this.2.2.le⟩
  have hD2 : D ⊆ closure Ω ×ˢ Icc 0 T := fun X hX => by
    have := hD1 hX; exact ⟨subset_closure this.1, this.2.1.le, this.2.2⟩
  have hrs : volume.restrict D ≤ volume.restrict (Ω ×ˢ Ioo 0 T) :=
    Measure.restrict_mono hD0 le_rfl
  exact hloc r x' y' s' t'' T₁ a b c u hr hr1 (by linarith)
    (fun X hX ξ => hell X (hD0 hX) ξ) (fun X hX => hbd X (hD0 hX))
    (fun i k => (ham i k).mono_measure hrs) (fun i => (hbm i).mono_measure hrs)
    (hcm.mono_measure hrs) (hW D hDo hDc hDsub) (hu.mono hD2)
    (fun X hX => hpos X (hD1 hX)) hd h1 h2

/-- **Interior Harnack inequality, uniform in the operator**, for `N ≥ 1`: for `Ω` open and
connected, `K ⊆ Ω` compact, `δ > 0`, `T`, `λ > 0` and `Λ` there is `C₁ > 0` such that every
nonnegative strong solution `u ∈ C(Ω̄ × [0, T])` of `u_t − aⁱʲ D_{ij} u − bⁱ D_i u − c u = 0`,
with `λ`-elliptic, `Λ`-bounded, measurable coefficients on `Ω × (0, T)`, satisfies
`u(x, s) ≤ C₁ u(y, t)` for `x, y ∈ K`, `s ≥ δ`, `t − s ≥ δ`, `t ≤ T`. -/
theorem harnack_meas {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩo : IsOpen Ω) (hΩc : IsPreconnected Ω) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (δ : ℝ) (hδ : 0 < δ) (T lam Λ : ℝ) (hlam : 0 < lam) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      (∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      (∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T))) →
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T))) →
      AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)) →
      ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u X) →
      ∀ s t : ℝ, δ ≤ s → δ ≤ t - s → t ≤ T →
        ∀ x ∈ K, ∀ y ∈ K, u (x, s) ≤ C₁ * u (y, t) := by
  set Λ' : ℝ := max Λ 0 with hΛ'
  have hΛ0 : 0 ≤ Λ' := le_max_right _ _
  obtain ⟨h₀, H, hh₀1, hH, hloc⟩ := local_harnack hN hlam hΛ0
  have hh₀ : 0 < h₀ := by linarith
  obtain ⟨C, hC, hKC, hCΩ, r₀, hr₀, hch⟩ := exists_harnack_chain (T := T) hΩo
    hΩc hK hKΩ hδ (a := 5 * h₀) (b := 11 * h₀) (by positivity) (by linarith)
  obtain ⟨ε, hε, hεΩ⟩ := hC.exists_cthickening_subset_open hΩo hCΩ
  have hκ : 0 < 10 * √(N : ℝ) + 1 := by positivity
  set r : ℝ := min (min r₀ 1) (min (ε / (10 * √(N : ℝ) + 1)) (δ / (2 * (h₀ + 1)))) with hrdef
  have hr : 0 < r := lt_min (lt_min hr₀ one_pos) (lt_min (by positivity) (by positivity))
  have hrr₀ : r ≤ r₀ := (min_le_left _ _).trans (min_le_left _ _)
  have hr1 : r ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hrε : r * (10 * √(N : ℝ) + 1) ≤ ε := by
    have := (min_le_right _ _).trans (min_le_left _ _) |>.trans_eq' hrdef.symm
    rwa [le_div_iff₀ hκ] at this
  have hrδ : r ^ 2 * (h₀ + 1) < δ := by
    have h1 : r ≤ δ / (2 * (h₀ + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    have : r ^ 2 ≤ r := by nlinarith
    nlinarith
  obtain ⟨M, hM⟩ := hch r hr hrr₀
  refine ⟨H ^ M, pow_pos (by linarith) M, ?_⟩
  intro a b c hell hbd ham hbm hcm u hu hW hpos s t hδs hδts htT x hx y hy
  have hbd' : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i k, |a X i k| ≤ Λ') ∧ ‖b X‖ ≤ Λ' ∧ |c X| ≤ Λ' :=
    fun X hX => ⟨fun i k => ((hbd X hX).1 i k).trans (le_max_left _ _),
      (hbd X hX).2.1.trans (le_max_left _ _), (hbd X hX).2.2.trans (le_max_left _ _)⟩
  refine hM u H hH ?_ x hx y hy s t hδs hδts htT
    (hpos _ ⟨hKΩ hy, by linarith, htT⟩)
  intro x' hx' y' hy' hd s' t' hs' h1 h2 htT'
  have hball : closedBall x' (r * (10 * √(N : ℝ) + 1)) ⊆ Ω :=
    ((closedBall_subset_cthickening hx' _).trans (cthickening_mono hrε C)).trans hεΩ
  have hstep := fun t'' (ht'' : t'' < T) h1' h2' => harnack_step_meas hloc hh₀ hr hr1 hrδ hball
    hell hbd' ham hbm hcm hu hW hpos hs' (t'' := t'') ht'' hd h1' h2'
  have hr2 : 0 < h₀ * r ^ 2 := by positivity
  rcases htT'.lt_or_eq with htT'' | htT''
  · exact hstep t' htT'' (by nlinarith) h2
  · -- `t' = T`: pass to the limit `t'' ↑ T`
    subst htT''
    set S : Set (EuclideanSpace ℝ (Fin N) × ℝ) := {y'} ×ˢ Ico (t' - h₀ * r ^ 2 / 2) t' with hS
    have hcl : (y', t') ∈ closure S := by
      rw [hS, closure_prod_eq, closure_singleton, closure_Ico (by linarith)]
      exact ⟨rfl, by linarith, le_rfl⟩
    have hSsub : S ⊆ closure Ω ×ˢ Icc 0 t' := by
      rintro ⟨z, τ⟩ ⟨hz, hτ⟩
      obtain rfl : z = y' := hz
      refine ⟨subset_closure (hCΩ hy'), ?_, hτ.2.le⟩
      have := hτ.1; nlinarith
    have hmemT : (y', t') ∈ closure Ω ×ˢ Icc 0 t' :=
      ⟨subset_closure (hCΩ hy'), by nlinarith, le_rfl⟩
    have hcw : ContinuousWithinAt (fun X => H * u X) S (y', t') :=
      continuousWithinAt_const.mul ((hu _ hmemT).mono hSsub)
    refine ContinuousWithinAt.closure_le hcl continuousWithinAt_const hcw ?_
    rintro ⟨z, τ⟩ ⟨hz, hτ⟩
    obtain rfl : z = y' := hz
    exact hstep τ hτ.2 (by have := hτ.1; nlinarith) (by have := hτ.2; nlinarith)

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska
