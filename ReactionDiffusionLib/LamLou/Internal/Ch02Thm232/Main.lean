/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.Instab
public import ReactionDiffusionLib.LamLou.Internal.Ch02Dyn.Stable

/-!
# Theorem 2.3.2, relative to the classical regularity of the semi-trivial states (internal)

Lam–Lou, Theorem 2.3.2 (p. 53). Assembly of the logistic equation, the global stability
criterion `NeuSys.gas_of_e3`, `tauEig_neg`, `instab_of_lt` and `no_coex`:

* `thm_2_3_2_i_rel`: part (i) (`τ > 1`, target `E₂ = (0, ṽ)`);
* `thm_2_3_2_rel`: both parts; part (ii) (`τ < 1`, target `E₁ = (ũ, 0)`) is part (i) for the
  exchanged and rescaled system `(v/τ, u/τ)` with `(1/τ, d/τ, d/τ, m/τ)`
  (`isCompetitionNeumannSolution_swap_scale`, `isCompetitionGAS_swap_scale`).

The only hypotheses beyond those of the statement `lamlou_thm_2_3_2` are `hE4v`, `hE4u`:
the classical regularity of the semi-trivial periodic states, i.e. a nonnegative, continuous,
`1`-periodic periodic strong solution `Θ` of `Θ_t − dΔΘ = Θ(m − Θ)` (resp. of
`τ Θ_t − dΔΘ = Θ(m − Θ)`), Neumann, is a classical solution of (2.35) as `(0, Θ)` (resp.
`(Θ, 0)`) (interior `C^{2,1}` regularity). For `N = 0`
the non-separability hypothesis fails and the statement is vacuous.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.thm_2_3_2_i_rel`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm232.thm_2_3_2_rel`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

open MeasureTheory Set Filter Topology TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Sys2
open ReactionDiffusionLib.LamLou.Internal.Ch02Dyn
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- In dimension `0` the non-separability hypothesis fails. -/
theorem sep_dim_zero {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    {m : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ} :
    ∃ (φ : EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x :=
  ⟨fun _ => 0, fun _ => 0, continuousOn_const, continuous_const, fun _ => rfl,
    fun _ _ _ => Subsingleton.elim _ _⟩

/-- Non-separability is invariant under multiplication of `m` by a nonzero constant. -/
theorem sep_of_sep_const_mul {Ω : Set E} {m : E × ℝ → ℝ} {k : ℝ} (hk : k ≠ 0)
    (h : ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => k * m (y, s)) t) x = g t • φ x) :
    ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x := by
  obtain ⟨φ, g, hφ, hg, hgp, h⟩ := h
  refine ⟨fun x => k⁻¹ • φ x, g, (continuous_const_smul k⁻¹).comp_continuousOn hφ, hg, hgp,
    fun x hx t => ?_⟩
  have e : (fun y => deriv (fun s => k * m (y, s)) t) =
      k • (fun y => deriv (fun s => m (y, s)) t) := funext fun y => by
    rw [deriv_const_mul_field]; rfl
  have h1 := h x hx t
  rw [e, gradient, fderiv_const_smul_field, Pi.smul_apply, map_smul, ← gradient] at h1
  change _ = g t • (k⁻¹ • φ x)
  rw [smul_comm, ← h1, smul_smul, inv_mul_cancel₀ hk, one_smul]

/-- **Theorem 2.3.2 (i), relative to the regularity input.** -/
theorem thm_2_3_2_i_rel {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ} (hτ : 1 < τ)
    (hd : 0 < d) {m : E × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hmint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t))
    (hsep : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x)
    (hE4v : ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
      IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun X => m X - Θ X) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
      IsCompetitionNeumannSolution Ω τ d d m 0 Θ) :
    ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
      (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
      IsCompetitionNeumannSolution Ω τ d d m 0 V ∧
      IsCompetitionGloballyAsymptoticallyStable Ω τ d d m 0 V := by
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    exact absurd sep_dim_zero hsep
  have hτ0 : 0 < τ := one_pos.trans hτ
  set M := extM Ω m with hMdef
  have hMc : ContinuousOn M (closure Ω ×ˢ univ) := continuousOn_extM hm.continuousOn
  have hMp : ∀ x t, M (x, t + 1) = M (x, t) := extM_per hmper
  have hMm : ∀ X ∈ Ω ×ˢ Ioi (0 : ℝ), m X = M X := fun X hX =>
    (extM_eq (subset_closure hX.1)).symm
  have hd' : ∀ i, 0 < (![d / τ, d] : Fin 2 → ℝ) i := fun i => by
    fin_cases i
    · exact div_pos hd hτ0
    · exact hd
  obtain ⟨P⟩ := exists_neuSys hN hΩ hd'
  have := P.compactSpace
  have hσ0 : 0 < (![1 / τ, 1] : Fin 2 → ℝ) 0 := one_div_pos.2 hτ0
  have hc : CompCoef Ω ![1 / τ, 1] M := ⟨fun i => by
    fin_cases i
    · exact hσ0.le
    · exact zero_le_one, hMc, hMp⟩
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  -- `λ < 0` and the semi-trivial state `E₁ = (Θ, 0)`
  obtain ⟨KM, hKM⟩ := holder_extM hΩ hm hmper
  have hMint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, M (x, t) := by
    rwa [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx =>
      intervalIntegral.integral_congr fun t _ => extM_eq (m := m) (subset_closure hx)]
  obtain ⟨lam, hlam⟩ := Ch02Comp.exists_isTauEig hΩ
    (hMc.mono (prod_mono subset_rfl (subset_univ _))) (fun x _ t => hMp x t) hτ0 hd
  have hlamneg := tauEig_neg hΩ (by norm_num) (by norm_num) ⟨KM, hKM⟩ (fun x _ t => hMp x t)
    hMint hτ0 hd hlam
  obtain ⟨φ, hφ, hφpos, -⟩ := hlam
  have hφ' : IsPeriodicParabolicStrongSolution Ω 1 (constA N ((![d / τ, d] : Fin 2 → ℝ) 0)) 0
      (fun X => (![1 / τ, 1] : Fin 2 → ℝ) 0 * M X) (fun X => -inwardUnitNormal Ω X.1) 0 φ
      (fun X => lam / τ * φ X) :=
    isPeriodicStrong_congr_c (fun X _ => by simp [div_eq_inv_mul]) hφ hΩ.isOpen
  obtain ⟨θ, hθD, hθfix, hθpos, -⟩ := P.tendsto_fix hΩ (hd' 0) hσ0 hc
    (div_neg_of_neg_of_pos hlamneg hτ0) hφ' hφpos
  have hθne : θ ≠ 0 := fun h => by
    have := hθpos ⟨x₀, subset_closure hx₀⟩
    rw [h] at this
    exact lt_irrefl _ this
  obtain ⟨Θ, hΘc, hΘp, hΘ0, hΘn, hΘu, hΘs⟩ := P.exists_periodic_of_fix hΩ (hd' 0) hc hθD hθfix
  -- instability of `E₁` and no coexistence
  have hne : ∃ y ∈ closure Ω, Θ (y, 0) ≠ 0 :=
    ⟨x₀, subset_closure hx₀, by rw [hΘ0 ⟨x₀, subset_closure hx₀⟩]; exact (hθpos _).ne'⟩
  obtain ⟨μ, hμ, ψ, hψ, hψpos⟩ := instab_of_lt hΩ P hτ hd hm hmper hsep hΘc hΘp hΘn hne hΘs
  have hnoco := no_coex hΩ hτ0 hτ.ne' hd P hm hmper hsep hc
  obtain ⟨θv, hθvD, hθvfix, hθvpos, hgas⟩ :=
    P.gas_of_e3 hΩ hτ0 hd' hc hθD hθfix hθne hΘu hμ hψ hψpos hnoco
  -- the state `E₂ = (0, Θ_v)` (periodic strong solution, through the species exchange)
  have hsw : sw (![0, θv] : Fin 2 → C(closure Ω, ℝ)) = ![θv, 0] := sw_vec _ _
  have hmem : (![θv, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.swap.D := by
    have := (P.mem_swap_D (x := ![0, θv])).2 hθvD
    rwa [hsw] at this
  have hfix' : P.swap.pmap (sw ![1 / τ, 1]) M ![θv, 0] = ![θv, 0] := by
    have := P.pmap_swap hc hθvD
    rwa [hsw, hθvfix, hsw] at this
  obtain ⟨V, hVc, hVp, hV0, hVn, -, hVs⟩ :=
    P.swap.exists_periodic_of_fix hΩ (hd' 1) hc.swap hmem hfix'
  have hVs' : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => m X - V X)
      (fun X => -inwardUnitNormal Ω X.1) 0 V (fun _ => 0) := by
    refine isPeriodicStrong_congr_c (fun X hX => ?_) hVs hΩ.isOpen
    simp only [sw, rev_zero_two, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [hMdef, extM_eq (subset_closure hX.1)]
  have hV := hE4v V hVc hVp hVn hVs'
  have hVM := isCompetitionNeumannSolution_congr_m hMm hV
  have hV0' : ∀ y : closure Ω, V ((y : E), 0) = θv y := fun y => by
    rw [hV0 y]
  have hVper : ∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t) :=
    fun x _ t _ => hVp x t
  have hpos := P.traj_pos_of_classical hΩ hτ0 hd' hc hVM
    (fun x hx => ⟨le_rfl, hVn _ ⟨hx, mem_univ _⟩⟩) 1
    ⟨x₀, subset_closure hx₀, by
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [hV0' ⟨x₀, subset_closure hx₀⟩]; exact (hθvpos _).ne'⟩
  refine ⟨V, fun X hX => ?_, hVper, hV, isCompetitionGAS_congr_m (fun X hX => (hMm X hX).symm)
    (hgas V hVM hV0' hVper)⟩
  have h := hpos X hX
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
  have e : X + ((0 : E), (1 : ℝ)) = (X.1, X.2 + 1) := Prod.ext (add_zero _) rfl
  rwa [e, hVp] at h

/-- **Theorem 2.3.2, relative to the regularity input** (the classical regularity of the
semi-trivial periodic states `ṽ`, hypothesis `hE4v`, and `ũ`, hypothesis `hE4u`); otherwise
exactly the conclusion of the statement `lamlou_thm_2_3_2`. -/
theorem thm_2_3_2_rel {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) {m : E × ℝ → ℝ} (hm : ContDiffOn ℝ 2 m (closure Ω ×ˢ Set.univ))
    (hmper : ∀ x ∈ closure Ω, ∀ t : ℝ, m (x, t + 1) = m (x, t))
    (hmint : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, m (x, t))
    (hsep : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, gradient (fun y => deriv (fun s => m (y, s)) t) x = g t • φ x)
    (hE4v : ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
      IsPeriodicParabolicStrongSolution Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun X => m X - Θ X) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
      IsCompetitionNeumannSolution Ω τ d d m 0 Θ)
    (hE4u : ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
      IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => (m X - Θ X) / τ)
        (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
      IsCompetitionNeumannSolution Ω τ d d m Θ 0) :
    (1 < τ → ∃ V : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < V X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → V (x, t + 1) = V (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m 0 V ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m 0 V) ∧
      (τ < 1 → ∃ U : E × ℝ → ℝ, (∀ X ∈ closure Ω ×ˢ Set.Ici 0, 0 < U X) ∧
        (∀ x ∈ closure Ω, ∀ t : ℝ, 0 ≤ t → U (x, t + 1) = U (x, t)) ∧
        IsCompetitionNeumannSolution Ω τ d d m U 0 ∧
        IsCompetitionGloballyAsymptoticallyStable Ω τ d d m U 0) := by
  refine ⟨fun hτ1 => thm_2_3_2_i_rel hΩ hτ1 hd hm hmper hmint hsep hE4v, fun hτ1 => ?_⟩
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
  have hτ0 : τ ≠ 0 := hτ.ne'
  -- part (i) for `(1/τ, d/τ, m/τ)`
  have hτ' : 1 < τ⁻¹ := (one_lt_inv₀ hτ).2 hτ1
  have hm' : ContDiffOn ℝ 2 (fun X => τ⁻¹ * m X) (closure Ω ×ˢ Set.univ) :=
    contDiffOn_const.mul hm
  have hmper' : ∀ x ∈ closure Ω, ∀ t : ℝ, τ⁻¹ * m (x, t + 1) = τ⁻¹ * m (x, t) :=
    fun x hx t => by rw [hmper x hx t]
  have hmint' : 0 < ∫ x in Ω, ∫ t in (0 : ℝ)..1, τ⁻¹ * m (x, t) := by
    simp only [intervalIntegral.integral_const_mul]
    rw [integral_const_mul]
    exact mul_pos hτi hmint
  have hsep' : ¬ ∃ (φ : E → E) (g : ℝ → ℝ),
      ContinuousOn φ (closure Ω) ∧ Continuous g ∧ (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ,
        gradient (fun y => deriv (fun s => τ⁻¹ * m (y, s)) t) x = g t • φ x :=
    fun h => hsep (sep_of_sep_const_mul (inv_ne_zero hτ0) h)
  have hE4v' : ∀ Θ : E × ℝ → ℝ, ContinuousOn Θ (closure Ω ×ˢ Set.univ) →
      (∀ x t, Θ (x, t + 1) = Θ (x, t)) → (∀ X ∈ closure Ω ×ˢ Set.univ, 0 ≤ Θ X) →
      IsPeriodicParabolicStrongSolution Ω 1
        (fun _ => (τ⁻¹ * d) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
        (fun X => τ⁻¹ * m X - Θ X) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0) →
      IsCompetitionNeumannSolution Ω τ⁻¹ (τ⁻¹ * d) (τ⁻¹ * d) (fun X => τ⁻¹ * m X) 0 Θ := by
    intro Θ hc hp hn hs
    have hs' := isPeriodicStrong_const_mul (k := τ) hτ.le hs
    have e : τ⁻¹ * d = d / τ := by ring
    rw [e] at hs'
    have hs'' := isPeriodicStrong_congr_c (c' := fun X => (m X - τ * Θ X) / τ)
      (fun X _ => by field_simp) hs' hΩ.isOpen
    have h := hE4u (fun X => τ * Θ X) (continuousOn_const.mul hc)
      (fun x t => by rw [hp]) (fun X hX => mul_nonneg hτ.le (hn X hX)) hs''
    exact isCompetitionNeumannSolution_swap_scale hτ h rfl rfl rfl (fun _ => rfl)
      (fun X => by simp) (fun X => by field_simp)
  obtain ⟨V, hVpos, hVper, hV, hgas⟩ := thm_2_3_2_i_rel hΩ hτ' (mul_pos hτi hd) hm' hmper'
    hmint' hsep' hE4v'
  -- back to `(τ, d, m)`: `U = τ V`
  have ei : τ⁻¹⁻¹ = τ := inv_inv τ
  refine ⟨fun X => τ * V X, fun X hX => mul_pos hτ (hVpos X hX),
    fun x hx t ht => by simp only [hVper x hx t ht], ?_, ?_⟩
  · exact isCompetitionNeumannSolution_swap_scale hτi hV ei.symm
      (by rw [ei]; field_simp) (by rw [ei]; field_simp) (fun X => by rw [ei]; field_simp)
      (fun X => by rw [ei]) (fun X => by simp)
  · exact isCompetitionGAS_swap_scale hτi hgas ei.symm
      (by rw [ei]; field_simp) (by rw [ei]; field_simp) (fun X => by rw [ei]; field_simp)
      (fun X => by rw [ei]) (fun X => by simp)

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm232

end
