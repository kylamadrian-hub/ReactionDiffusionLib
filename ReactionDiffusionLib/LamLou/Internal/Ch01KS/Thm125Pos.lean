/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.KSLocal
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.HarnackChain
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSolution

/-!
# Lam–Lou, Theorem 1.2.5, (1.17), for `N ≥ 1` (internal)

The interior Harnack inequality `u(x, s) ≤ C₁ u(y, t)` for `x, y ∈ K`, `s ≥ δ`, `t − s ≥ δ`,
`t ≤ T`, when `N ≥ 1`: the local forward Harnack inequality `local_harnack` at one small scale
`r`, chained along `exists_harnack_chain`. For `t = T` the local inequality is obtained from
`t'' < T` by continuity of `u` on `Ω̄ × [0, T]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.lamlou_thm_1_2_5_i_pos`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.2.5, (1.17), p. 11.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Continuous coefficients are bounded on the compact set `Ω̄ × [0, T]`. -/
theorem exists_coeff_bound {Ω : Set 𝔼} {T : ℝ} (hΩ : Bornology.IsBounded Ω)
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c : 𝔼 × ℝ → ℝ}
    (ha : ContinuousOn a (closure Ω ×ˢ Icc 0 T)) (hb : ContinuousOn b (closure Ω ×ˢ Icc 0 T))
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 T)) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ X ∈ closure Ω ×ˢ Icc 0 T,
      (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ := by
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) T) := hΩ.isCompact_closure.prod isCompact_Icc
  have hf : ContinuousOn (fun X => ∑ i, ∑ k, |a X i k| + ‖b X‖ + |c X|)
      (closure Ω ×ˢ Icc 0 T) := by
    refine ContinuousOn.add (ContinuousOn.add ?_ (continuous_norm.comp_continuousOn hb))
      (continuous_abs.comp_continuousOn hc)
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun k _ => ?_
    exact continuous_abs.comp_continuousOn
      ((continuous_id.matrix_elem i k).comp_continuousOn ha)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf
  refine ⟨max C 0, le_max_right _ _, fun X hX => ?_⟩
  have h1 := (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hC X hX))
  have hs : ∀ i, 0 ≤ ∑ k, |a X i k| := fun i => Finset.sum_nonneg fun k _ => abs_nonneg _
  have hss : 0 ≤ ∑ i, ∑ k, |a X i k| := Finset.sum_nonneg fun i _ => hs i
  refine ⟨fun i k => ?_, ?_, ?_⟩
  · have e1 : |a X i k| ≤ ∑ k, |a X i k| :=
      Finset.single_le_sum (f := fun k => |a X i k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)
    have e2 : ∑ k, |a X i k| ≤ ∑ i, ∑ k, |a X i k| :=
      Finset.single_le_sum (f := fun i => ∑ k, |a X i k|) (fun i _ => hs i) (Finset.mem_univ i)
    have := norm_nonneg (b X); have := abs_nonneg (c X)
    exact le_max_of_le_left (by linarith)
  · have := abs_nonneg (c X)
    exact le_max_of_le_left (by linarith)
  · have := norm_nonneg (b X)
    exact le_max_of_le_left (by linarith)


/-- One application of `local_harnack` inside `Ω × (0, T)`, for `t'' < T`. -/
theorem harnack_step (hn : 0 < n) {Ω : Set 𝔼} {T lam Λ h₀ H r δ s' t'' : ℝ} {x' y' : 𝔼}
    {a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ} {b : 𝔼 × ℝ → 𝔼} {c u : 𝔼 × ℝ → ℝ}
    (hloc : ∀ (ρ : ℝ) (x y : 𝔼) (s t T₁ : ℝ)
      (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (c u : 𝔼 × ℝ → ℝ),
      0 < ρ → ρ ≤ 1 → t < T₁ →
      (∀ X ∈ harnackDom x ρ s h₀ T₁, ∀ ξ : 𝔼,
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
    (ha : ContinuousOn a (closure Ω ×ˢ Icc 0 T)) (hb : ContinuousOn b (closure Ω ×ˢ Icc 0 T))
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 T))
    (hell : ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ closure Ω ×ˢ Icc 0 T, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ)
    (hu : ContinuousOn u (closure Ω ×ˢ Icc 0 T))
    (hW : ∀ Q' : Set (𝔼 × ℝ), IsOpen Q' → IsCompact (closure Q') →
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
  have hD1 : D ⊆ Ω ×ˢ Ioc 0 T := fun X hX => by
    have := hDsub (subset_closure hX); exact ⟨this.1, this.2.1, this.2.2.le⟩
  have hD2 : D ⊆ closure Ω ×ˢ Icc 0 T := fun X hX => by
    have := hD1 hX; exact ⟨subset_closure this.1, this.2.1.le, this.2.2⟩
  have hm := hDo.measurableSet
  exact hloc r x' y' s' t'' T₁ a b c u hr hr1 (by linarith)
    (fun X hX ξ => hell X (hD1 hX) ξ) (fun X hX => hbd X (hD2 hX))
    (fun i k => ((continuous_id.matrix_elem i k).comp_continuousOn
      (ha.mono hD2)).aestronglyMeasurable hm)
    (fun i => ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_continuousOn
      (hb.mono hD2)).aestronglyMeasurable hm)
    ((hc.mono hD2).aestronglyMeasurable hm) (hW D hDo hDc hDsub) (hu.mono hD2)
    (fun X hX => hpos X (hD1 hX)) hd h1 h2


/-- **Lam–Lou, Theorem 1.2.5, (1.17)**, for `N ≥ 1`. -/
theorem lamlou_thm_1_2_5_i_pos {N : ℕ} (hN : 0 < N) {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : LamLou.IsParabolicSetting Ω T a b c) (K : Set (EuclideanSpace ℝ (Fin N)))
    (hK : IsCompact K) (hKΩ : K ⊆ Ω) (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        LamLou.IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ K, ∀ y ∈ K, u (x, s) ≤ C₁ * u (y, t) := by
  obtain ⟨hΩd, hT, ha, hb, hc, lam0, hlam0, hell⟩ := hset
  obtain ⟨hΩsb, hΩc⟩ := TauCeti.PDE.isSmoothConnectedDomain_iff.mp hΩd
  obtain ⟨Λ, hΛ, hbd⟩ := exists_coeff_bound hΩsb.isBounded ha hb hc
  obtain ⟨h₀, H, hh₀1, hH, hloc⟩ := local_harnack hN hlam0 hΛ
  have hh₀ : 0 < h₀ := by linarith
  obtain ⟨C, hC, hKC, hCΩ, r₀, hr₀, hch⟩ := exists_harnack_chain (T := T) hΩsb.isOpen
    hΩc.isPreconnected hK hKΩ hδ (a := 5 * h₀) (b := 11 * h₀) (by positivity) (by linarith)
  obtain ⟨ε, hε, hεΩ⟩ := hC.exists_cthickening_subset_open hΩsb.isOpen hCΩ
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
  intro u hu hW hpos s t hs ht hδs hδts x hx y hy
  refine hM u H hH ?_ x hx y hy s t hδs hδts ht.2 (hpos _ ⟨hKΩ hy, by linarith, ht.2⟩)
  intro x' hx' y' hy' hd s' t' hs' h1 h2 htT
  have hball : closedBall x' (r * (10 * √(N : ℝ) + 1)) ⊆ Ω :=
    ((closedBall_subset_cthickening hx' _).trans (cthickening_mono hrε C)).trans hεΩ
  have hstep := fun t'' (ht'' : t'' < T) h1' h2' => harnack_step hN hloc hh₀ hr hr1 hrδ hball ha
    hb hc hell hbd hu hW hpos hs' (t'' := t'') ht'' hd h1' h2'
  have hr2 : 0 < h₀ * r ^ 2 := by positivity
  rcases htT.lt_or_eq with htT' | htT'
  · exact hstep t' htT' (by nlinarith) h2
  · -- `t' = T`: pass to the limit `t'' ↑ T`
    subst htT'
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

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
