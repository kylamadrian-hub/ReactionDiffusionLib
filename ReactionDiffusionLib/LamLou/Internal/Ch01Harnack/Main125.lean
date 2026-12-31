/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Main126
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.Pos

/-!
# Harnack inequality up to the boundary, (1.18) (internal)

`lamlou_125ii`, with exactly the type of `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_ii`. For
fixed `T` and coefficients, compactness of `Ω̄ × [0, T]` and of `∂Ω × [0, T]` gives the
constants `λ, Λ, κ` of `HData` (`exists_consts`; `p` and `p⁰` are continuous on `∂Ω × [0, T]` by
the modulus `ω`, `p · n > 0` there, and the normal is continuous on `∂Ω`). For `N ≥ 1` the
lagged inequality (`lagged`, lags in `[ℓ, 2ℓ]`) is iterated (`chain_lag`) to reach every lag
`t − s ≥ δ`; `t = T` by continuity. For `N = 0` the equation is an ODE (`zero_backward`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.lamlou_125ii`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

open MeasureTheory Set Filter Metric Topology TauCeti TauCeti.PDE

/-- A modulus of continuity gives continuity. -/
theorem continuousOn_of_modulus {α β : Type*} [MetricSpace α] [SeminormedAddCommGroup β]
    {f : α → β} {S : Set α} {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ X ∈ S, ∀ Y ∈ S, ‖f X - f Y‖ ≤ ω (dist X Y)) : ContinuousOn f S := by
  intro X hX
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ, hδ, hδω⟩ := Metric.tendsto_nhdsWithin_nhds.1 hω ε hε
  refine ⟨δ, hδ, fun {Y} hY hYX => ?_⟩
  rcases eq_or_ne Y X with rfl | hne
  · simpa using hε
  have hpos : 0 < dist Y X := dist_pos.2 hne
  have hmem : dist Y X ∈ Ioi (0 : ℝ) := hpos
  have hd' : dist (dist Y X) 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hpos]; exact hYX
  have h1 := hδω hmem hd'
  rw [Real.dist_eq, sub_zero] at h1
  rw [dist_eq_norm]
  exact (h Y hY X hX).trans_lt ((le_abs_self _).trans_lt h1)

/-- **The constants of `HData` for fixed coefficients**, by compactness. -/
theorem exists_consts {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
      ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y)) :
    ∃ lam Λ κ : ℝ, 0 < lam ∧ 0 < κ ∧ 0 ≤ Λ ∧
      (∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) ∧
      (∀ X ∈ Ω ×ˢ Ioc 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) ∧
      (∀ X ∈ frontier Ω ×ˢ Icc 0 T,
        κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
          p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1)) := by
  obtain ⟨⟨hΩ, -, hac, hbc, hcc, lam, hlam, hell⟩, hpn, -⟩ := hset
  have hb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hK : IsCompact (closure Ω ×ˢ Icc 0 T) := hb.isCompact_closure.prod isCompact_Icc
  have hF : IsCompact (frontier Ω ×ˢ Icc 0 T) :=
    (hb.isCompact_closure.of_isClosed_subset isClosed_frontier frontier_subset_closure).prod
      isCompact_Icc
  have hKsub : Ω ×ˢ Ioc 0 T ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_closure Ioc_subset_Icc_self
  -- bounds of the coefficients
  have hA : ContinuousOn (fun X => ∑ i, ∑ j, |a X i j|) (closure Ω ×ˢ Icc 0 T) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ => ?_
    exact (((continuous_apply j).comp (continuous_apply i)).comp_continuousOn hac).abs
  obtain ⟨BA, hBA⟩ := hK.exists_bound_of_continuousOn hA
  obtain ⟨Bb, hBb⟩ := hK.exists_bound_of_continuousOn hbc
  obtain ⟨Bc, hBc⟩ := hK.exists_bound_of_continuousOn hcc
  -- the boundary data
  have hpc : ContinuousOn p (frontier Ω ×ˢ Icc 0 T) :=
    continuousOn_of_modulus hω fun X hX Y hY => (hmod X hX Y hY).1
  have hp0c : ContinuousOn p0 (frontier Ω ×ˢ Icc 0 T) :=
    continuousOn_of_modulus hω fun X hX Y hY => by
      rw [Real.norm_eq_abs]; exact (hmod X hX Y hY).2
  obtain ⟨L, hL⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hn : ContinuousOn (fun X : EuclideanSpace ℝ (Fin N) × ℝ => -inwardUnitNormal Ω X.1)
      (frontier Ω ×ˢ Icc 0 T) :=
    hL.continuousOn.comp continuous_fst.continuousOn fun X hX => hX.1
  have hnc : ContinuousOn (fun X => inner ℝ (p X) (-inwardUnitNormal Ω X.1))
      (frontier Ω ×ˢ Icc 0 T) := hpc.inner hn
  obtain ⟨B1, hB1⟩ := hF.exists_bound_of_continuousOn (hnc.inv₀ fun X hX => (hpn X hX).ne')
  obtain ⟨Bn, hBn⟩ := hF.exists_bound_of_continuousOn hn
  obtain ⟨BP, hBP⟩ := hF.exists_bound_of_continuousOn hpc
  obtain ⟨BP0, hBP0⟩ := hF.exists_bound_of_continuousOn hp0c
  have hB1' : 0 < max B1 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  obtain ⟨κ₀, hκ₀⟩ : ∃ κ₀ : ℝ, κ₀ = (max B1 1)⁻¹ := ⟨_, rfl⟩
  have hκ₀0 : 0 < κ₀ := by rw [hκ₀]; exact inv_pos.2 hB1'
  have hBn1 : 1 ≤ max Bn 1 := le_max_right _ _
  have hBP1 : 1 ≤ max BP 0 + 1 := by linarith [le_max_right BP 0]
  have hprod : 0 < (max BP 0 + 1) * max Bn 1 := by positivity
  refine ⟨lam, max (max BA (max Bb Bc)) (max (BP0 / κ₀) 0), κ₀ / ((max BP 0 + 1) * max Bn 1),
    hlam, div_pos hκ₀0 hprod, le_max_of_le_right (le_max_right _ _), hell, ?_, ?_⟩
  · intro X hX
    have hX' := hKsub hX
    refine ⟨fun i j => ?_, ?_, ?_⟩
    · have h1 : |a X i j| ≤ ∑ j', |a X i j'| :=
        Finset.single_le_sum (f := fun j' => |a X i j'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_univ j)
      have h2 : ∑ j', |a X i j'| ≤ ∑ i', ∑ j', |a X i' j'| :=
        Finset.single_le_sum (f := fun i' => ∑ j', |a X i' j'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
      have h3 := hBA X hX'
      rw [Real.norm_eq_abs] at h3
      have h4 := le_abs_self (∑ i', ∑ j', |a X i' j'|)
      have h5 : BA ≤ max (max BA (max Bb Bc)) (max (BP0 / κ₀) 0) :=
        (le_max_left _ _).trans (le_max_left _ _)
      linarith
    · exact (hBb X hX').trans (((le_max_left _ _).trans (le_max_right _ _)).trans
        (le_max_left _ _))
    · have h3 := hBc X hX'
      rw [Real.norm_eq_abs] at h3
      exact h3.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_left _ _))
  · intro X hX
    set f := inner ℝ (p X) (-inwardUnitNormal Ω X.1) with hf
    have hfpos : 0 < f := hpn X hX
    have hfκ : κ₀ ≤ f := by
      have h1 : ‖f⁻¹‖ ≤ B1 := hB1 X hX
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hfpos)] at h1
      rw [hκ₀]
      exact (inv_le_comm₀ hfpos hB1').1 (h1.trans (le_max_left _ _))
    have hCS : f ≤ ‖p X‖ * max Bn 1 := by
      refine (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (hBn X hX).trans (le_max_left _ _)
    have hpB : ‖p X‖ ≤ (max BP 0 + 1) * max Bn 1 := by
      have h1 : ‖p X‖ ≤ max BP 0 + 1 := by linarith [hBP X hX, le_max_left BP 0]
      exact h1.trans (le_mul_of_one_le_right (by linarith) hBn1)
    have hκeq : κ₀ / ((max BP 0 + 1) * max Bn 1) * ((max BP 0 + 1) * max Bn 1) = κ₀ :=
      div_mul_cancel₀ _ hprod.ne'
    have hκ0 : 0 ≤ κ₀ / ((max BP 0 + 1) * max Bn 1) := (div_pos hκ₀0 hprod).le
    refine ⟨?_, ?_, ?_⟩
    · calc κ₀ / ((max BP 0 + 1) * max Bn 1) * ‖p X‖
          ≤ κ₀ / ((max BP 0 + 1) * max Bn 1) * ((max BP 0 + 1) * max Bn 1) :=
            mul_le_mul_of_nonneg_left hpB hκ0
        _ = κ₀ := hκeq
        _ ≤ f := hfκ
    · have h1 : κ₀ / ((max BP 0 + 1) * max Bn 1) * max Bn 1 ≤ ‖p X‖ * max Bn 1 := by
        calc κ₀ / ((max BP 0 + 1) * max Bn 1) * max Bn 1
            ≤ κ₀ / ((max BP 0 + 1) * max Bn 1) * ((max BP 0 + 1) * max Bn 1) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) hBP1) hκ0
          _ = κ₀ := hκeq
          _ ≤ ‖p X‖ * max Bn 1 := hfκ.trans hCS
      exact le_of_mul_le_mul_right h1 (by linarith)
    · have h1 := hBP0 X hX
      rw [Real.norm_eq_abs] at h1
      have hB0 : 0 ≤ BP0 := (abs_nonneg _).trans h1
      have h2 : BP0 ≤ BP0 / κ₀ * f := by
        calc BP0 = BP0 / κ₀ * κ₀ := (div_mul_cancel₀ _ hκ₀0.ne').symm
          _ ≤ BP0 / κ₀ * f := mul_le_mul_of_nonneg_left hfκ (div_nonneg hB0 hκ₀0.le)
      have h3 : BP0 / κ₀ * f ≤ max (max BA (max Bb Bc)) (max (BP0 / κ₀) 0) * f :=
        mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hfpos.le
      linarith [le_abs_self (p0 X)]

/-- **Iteration of the lagged inequality** to all lags `≥ ℓ`. -/
theorem chain_lag {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hpos : ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ u X)
    {ℓ C s₀ : ℝ} (hℓ : 0 < ℓ) (hC : 1 ≤ C)
    (H : ∀ s t : ℝ, s₀ ≤ s → ℓ ≤ t - s → t - s ≤ 2 * ℓ → t < T →
      ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, s) ≤ C * u (y, t)) (hs₀ : 0 < s₀) :
    ∀ n : ℕ, ∀ s t : ℝ, s₀ ≤ s → ℓ ≤ t - s → t - s < ((n : ℝ) + 2) * ℓ → t < T →
      ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, s) ≤ C ^ (n + 1) * u (y, t) := by
  intro n
  induction n with
  | zero =>
    intro s t hs h1 h2 htT x hx y hy
    rw [zero_add, pow_one]
    exact H s t hs h1 (by push_cast at h2; linarith) htT x hx y hy
  | succ n ih =>
    intro s t hs h1 h2 htT x hx y hy
    have hu0 : 0 ≤ u (y, t) := hpos _ ⟨hy, by linarith, htT.le⟩
    by_cases hL : t - s ≤ 2 * ℓ
    · calc u (x, s) ≤ C * u (y, t) := H s t hs h1 hL htT x hx y hy
        _ ≤ C ^ (n + 1 + 1) * u (y, t) :=
          mul_le_mul_of_nonneg_right (le_self_pow₀ hC (by omega)) hu0
    · rw [not_le] at hL
      have e : (((n + 1 : ℕ) : ℝ) + 2) * ℓ = ((n : ℝ) + 2) * ℓ + ℓ := by push_cast; ring
      have h2' : t - (s + ℓ) < ((n : ℝ) + 2) * ℓ := by linarith
      have hA := ih (s + ℓ) t (by linarith) (by linarith) h2' htT x hx y hy
      have hB := H s (s + ℓ) hs (by linarith) (by linarith) (by linarith) x hx x hx
      calc u (x, s) ≤ C * u (x, s + ℓ) := hB
        _ ≤ C * (C ^ (n + 1) * u (y, t)) := mul_le_mul_of_nonneg_left hA (by linarith)
        _ = C ^ (n + 1 + 1) * u (y, t) := by ring

/-- **Lam–Lou, Theorem 1.2.5, (1.18)** (internal), with exactly the type of
`ReactionDiffusionLib.LamLou.lamlou_thm_1_2_5_ii`. -/
theorem lamlou_125ii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hmod : ∃ ω : ℝ → ℝ, Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      ∀ X ∈ frontier Ω ×ˢ Icc 0 T, ∀ Y ∈ frontier Ω ×ˢ Icc 0 T,
        ‖p X - p Y‖ ≤ ω (dist X Y) ∧ |p0 X - p0 Y| ≤ ω (dist X Y))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContinuousOn u (closure Ω ×ˢ Icc 0 T) →
      (∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
        closure Q' ⊆ Ω ×ˢ Ioo 0 T →
        IsParabolicStrongSolution ((N : ℝ) + 1) Q' a b c (fun _ => 0) u) →
      (∀ X ∈ (Ω ×ˢ Ioc 0 T), 0 ≤ u X) →
      IsParabolicClassicalBoundarySubsolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      IsParabolicClassicalBoundarySupersolution Ω (Icc 0 T) (Ioc 0 T) p p0
        (fun _ => 0) u →
      ∀ s t : ℝ, s ∈ Icc 0 T → t ∈ Icc 0 T → δ ≤ s → δ ≤ t - s →
        ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, s) ≤ C₁ * u (y, t) := by
  obtain ⟨ω, hω, hmod'⟩ := hmod
  obtain ⟨lam, Λ, κ, hlam, hκ, hΛ, hell, hbd, hobl⟩ := exists_consts hset hω hmod'
  obtain ⟨⟨hΩ, hT, hac, hbc, hcc, -⟩, -, hp0⟩ := hset
  rcases Nat.eq_zero_or_pos N with hN | hN
  · -- `N = 0`: an ODE
    subst hN
    refine ⟨Real.exp (Λ * T), Real.exp_pos _, ?_⟩
    intro u hu hsol hpos _ _ s t _ ht hδs hst x hx y hy
    have hΩu : Ω = univ := eq_univ_of_forall fun z => by rw [Subsingleton.elim z x]; exact hx
    subst hΩu
    rw [Subsingleton.elim x 0, Subsingleton.elim y 0]
    have hcb : ∀ X ∈ (univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo 0 T, |c X| ≤ Λ :=
      fun X hX => (hbd X ⟨hX.1, hX.2.1, hX.2.2.le⟩).2.2
    have hu' : ContinuousOn u ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 T) := by
      simpa only [closure_univ] using hu
    have hc0 : ∀ z : EuclideanSpace ℝ (Fin 0), ContinuousOn (fun t => u (z, t)) (Icc 0 T) :=
      fun z => hu'.comp (Continuous.prodMk_right z).continuousOn fun _ ht => ⟨mem_univ _, ht⟩
    have hnn : ∀ t ∈ Icc 0 T, 0 ≤ u (0, t) := by
      intro t ht
      rcases ht.1.lt_or_eq with h | h
      · exact hpos _ ⟨mem_univ _, h, ht.2⟩
      · rw [← h]
        have hcl : (0 : ℝ) ∈ closure (Ioo 0 T) := by
          rw [closure_Ioo hT.ne]; exact ⟨le_rfl, hT.le⟩
        exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
          ((hc0 0 0 ⟨le_rfl, hT.le⟩).mono Ioo_subset_Icc_self)
          fun t ht => hpos _ ⟨mem_univ _, ht.1, ht.2.le⟩
    have hsT : s < T := by linarith [ht.2]
    rcases ht.2.lt_or_eq with htT | htT
    · exact Ch01Huska.zero_backward hΛ hcb hu' hsol hnn (by linarith) (by linarith) htT
    · rw [htT]
      exact le_at_T hsT continuousWithinAt_const
        ((hc0 0 T ⟨hT.le, le_rfl⟩).mono fun _ h => ⟨by linarith [h.1], h.2.le⟩)
        fun t' ht' => Ch01Huska.zero_backward hΛ hcb hu' hsol hnn (by linarith) ht'.1 ht'.2
  obtain ⟨ℓ, hℓ, hℓδ, C, hC, H⟩ := lagged hN hΩ κ hκ ω hω δ hδ lam Λ hlam
  refine ⟨C ^ (⌈T / ℓ⌉₊ + 1), by positivity, ?_⟩
  intro u hu hsol hpos hBsub hBsup s t _ ht hδs hst x hx y hy
  have hd : HData Ω T lam Λ κ ω a b p c p0 u :=
    { ha := hac, hb := hbc, hc := hcc, hell := hell, hbd := hbd,
      hobl := fun X hX => ⟨(hobl X hX).1, (hobl X hX).2.1, hp0 X hX, (hobl X hX).2.2⟩,
      hmod := hmod', hu := hu, hsol := hsol, hpos := hpos, hBsub := hBsub, hBsup := hBsup }
  have Hc := chain_lag hpos hℓ hC (H T a b p c p0 u hd) (s₀ := δ / 2) (by positivity)
    ⌈T / ℓ⌉₊
  have hT' : T ≤ (⌈T / ℓ⌉₊ : ℝ) * ℓ := by
    have := Nat.le_ceil (T / ℓ); rwa [div_le_iff₀ hℓ] at this
  have e : ((⌈T / ℓ⌉₊ : ℝ) + 2) * ℓ = (⌈T / ℓ⌉₊ : ℝ) * ℓ + 2 * ℓ := by ring
  have hsT : s + ℓ < T := by linarith [ht.2]
  rcases ht.2.lt_or_eq with htT | htT
  · exact Hc s t (by linarith) (by linarith) (by linarith) htT x hx y hy
  · rw [htT]
    exact le_at_T hsT continuousWithinAt_const (cwa_time hu (by linarith) hsT hy)
      fun t' ht' => Hc s t' (by linarith) (by linarith [ht'.1]) (by linarith [ht'.2]) ht'.2
        x hx y hy

end ReactionDiffusionLib.LamLou.Internal.Ch01Harnack

end
