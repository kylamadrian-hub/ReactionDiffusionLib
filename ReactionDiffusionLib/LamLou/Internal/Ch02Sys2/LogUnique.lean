/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.PerSol
public import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.Strict
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos

/-!
# The periodic logistic equation: uniqueness of the positive periodic state (internal)

Lam–Lou §2.3, the logistic equation (2.36) divided by `τ`, on the axis `x_1 = 0` of the
competition system, without the results of App. C.

* `axis_sol_le`: solutions with ordered axis data are ordered on `Ω̄ × [0, T]`;
* `isTauEig_zero_of_periodic`: if `(θ, 0)` is a fixed point with `θ ≢ 0`, its periodic solution
  `Θ` gives `λ(1, d_0, σ_0 (m − Θ)) = 0` (`Ch02Comp.isTauEig_zero_of_pos`);
* `eq_of_fix_le`: two such fixed points with `θ ≤ θ'` are equal (`σ_0 > 0`): otherwise
  `Θ ≤ Θ'` with strict inequality somewhere in `Ω × (0, 1)` and the strict comparison
  `Ch02Comp.isTauEig_lt_of_potential` gives `0 < 0`;
* `fix_le_upper`: every axis fixed point lies below the maximal state of `exists_upper_fix`;
* `fix_unique`: two nonzero axis fixed points are equal.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.isTauEig_zero_of_periodic`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.eq_of_fix_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.fix_unique`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys ReactionDiffusionLib.LamLou.Internal.Ch02Comp

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Ordered axis data give ordered solutions.** -/
theorem axis_sol_le (hc : CompCoef Ω σ m) {T : ℝ} (hT : 0 ≤ T) {R : ℝ}
    (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : P.Sol σ m 0 T u)
    (hu' : P.Sol σ m 0 T u') (hb : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R)
    (hb' : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u' i X ∧ u' i X ≤ R)
    (h0 : ∀ y ∈ closure Ω, u 0 (y, 0) ≤ u' 0 (y, 0)) (h1 : ∀ y ∈ closure Ω, u' 1 (y, 0) = 0) :
    ∀ X ∈ closure Ω ×ˢ Icc 0 T, u 0 X ≤ u' 0 X := by
  have o1 := bound_open hmR hb
  have o2 := bound_open hmR hb'
  have hcmp := IsCompSol.compete P.hyp hu' hu hc.hσ (fun X hX => ⟨(o2 X hX).1, (o2 X hX).2.1,
    (o1 X hX).2.1⟩) (fun X hX => ⟨(o1 X hX).2.2 0, (o2 X hX).2.2 1⟩) (fun z hz => by
      rw [h1 z hz]
      exact ⟨h0 z hz, (hb 1 _ ⟨hz, le_rfl, hT⟩).1⟩)
  exact fun X hX => (hcmp X.1 hX.1 X.2 hX.2).1

/-- **Zero principal eigenvalue for the periodic state**: a nonnegative periodic strong solution
`Θ ≢ 0` of `Θ_t − d ΔΘ − s (m − Θ) Θ = 0` (Neumann) gives `λ(1, d, s (m − Θ)) = 0`. -/
theorem isTauEig_zero_of_periodic (hΩ : IsSmoothConnectedDomain Ω) {d₀ s : ℝ} (hd : 0 < d₀)
    (hm : ContinuousOn m (closure Ω ×ˢ univ)) (hmper : ∀ x t, m (x, t + 1) = m (x, t))
    {Θ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hΘc : ContinuousOn Θ (closure Ω ×ˢ univ))
    (hΘp : ∀ x t, Θ (x, t + 1) = Θ (x, t)) (hΘn : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), 0 ≤ Θ X)
    (hne : ∃ y ∈ closure Ω, Θ (y, 0) ≠ 0)
    (hΘs : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N d₀) 0
      (fun X => s * (m X - Θ X)) (fun X => -inwardUnitNormal Ω X.1) 0 Θ (fun _ => 0)) :
    IsTauEig Ω 1 d₀ (fun X => s * (m X - Θ X)) 0 := by
  have hcC : ContinuousOn (fun X => s * (m X - Θ X)) (closure Ω ×ˢ univ) :=
    continuousOn_const.mul (hm.sub hΘc)
  have h1c : ContinuousOn (fun y => Θ (y, 1)) (closure Ω) :=
    hΘc.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, mem_univ _⟩
  obtain ⟨y, hy, hy0⟩ := hne
  obtain ⟨x, hx, hx0⟩ := exists_mem_ne_zero h1c ⟨y, hy, by
    have e := hΘp y 0
    rw [zero_add] at e
    rwa [e]⟩
  refine isTauEig_zero_of_pos hΩ (hcC.mono (prod_mono subset_rfl (subset_univ _)))
    (fun x _ t => by simp only [hmper, hΘp]) one_pos hd ?_
    (fun X hX => hΘn X ⟨hX.1, mem_univ _⟩) ⟨(x, 1), ⟨hx, zero_lt_one, le_rfl⟩, hx0⟩
  simp only [div_one]
  exact hΘs

theorem exists_ne_zero_of_ne {θ : C(closure Ω, ℝ)} (hne : θ ≠ 0) :
    ∃ y : closure Ω, θ y ≠ 0 := by
  by_contra h
  push Not at h
  exact hne (ContinuousMap.ext h)

/-- **Two ordered nonzero axis fixed points are equal** (`σ_0 > 0`). See the module
docstring. -/
theorem eq_of_fix_le (hΩ : IsSmoothConnectedDomain Ω) (hd : 0 < d 0) (hσ0 : 0 < σ 0)
    (hc : CompCoef Ω σ m) {θ θ' : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hθ' : (![θ', 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hfix : P.pmap σ m ![θ, 0] = ![θ, 0]) (hfix' : P.pmap σ m ![θ', 0] = ![θ', 0])
    (hne : θ ≠ 0) (hle : ∀ y, θ y ≤ θ' y) : θ = θ' := by
  obtain ⟨Θ, hΘc, hΘp, hΘ0, hΘn, hΘu, hΘs⟩ := P.exists_periodic_of_fix hΩ hd hc hθ hfix
  obtain ⟨Θ', hΘc', hΘp', hΘ0', hΘn', hΘu', hΘs'⟩ := P.exists_periodic_of_fix hΩ hd hc hθ' hfix'
  -- the order of the periodic states
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc ![θ, θ']
  have hR1 : ∀ y, θ y ≤ R := fun y => (le_abs_self _).trans (by simpa using hxR 0 y)
  have hR2 : ∀ y, θ' y ≤ R := fun y => (le_abs_self _).trans (by simpa using hxR 1 y)
  have hxR1 : ∀ i y, (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) i y ≤ R := fun i y => by
    fin_cases i
    · simpa using hR1 y
    · simpa using hR0
  have hxR2 : ∀ i y, (![θ', 0] : Fin 2 → C(closure Ω, ℝ)) i y ≤ R := fun i y => by
    fin_cases i
    · simpa using hR2 y
    · simpa using hR0
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR0 hmR hθ hxR1
  obtain ⟨u', hu', hu0', hb'⟩ := P.exists_sol' hc le_rfl hR0 hmR hθ' hxR2
  have hord := P.axis_sol_le hc zero_le_one hmR hu hu' hb hb'
    (fun y hy => by rw [hu0 0 ⟨y, hy⟩, hu0' 0 ⟨y, hy⟩]; simpa using hle ⟨y, hy⟩)
    (fun y hy => by rw [hu0' 1 ⟨y, hy⟩]; simp)
  have hΘΘ' : ∀ X ∈ closure Ω ×ˢ Icc 0 1, Θ X ≤ Θ' X := fun X hX => by
    rw [hΘu 1 u R le_rfl hu hu0 hb X hX, hΘu' 1 u' R le_rfl hu' hu0' hb' X hX]
    exact hord X hX
  -- both eigenvalues vanish
  obtain ⟨y₀, hy₀⟩ := exists_ne_zero_of_ne hne
  have hpos : 0 < θ y₀ := lt_of_le_of_ne ((P.mem_D.1 hθ 0).2 y₀) (Ne.symm (by simpa using hy₀))
  have e1 := isTauEig_zero_of_periodic hΩ hd hc.cont hc.per hΘc hΘp hΘn
    ⟨y₀, y₀.2, by rw [hΘ0 y₀]; exact hy₀⟩ hΘs
  have e2 := isTauEig_zero_of_periodic hΩ hd hc.cont hc.per hΘc' hΘp' hΘn'
    ⟨y₀, y₀.2, by rw [hΘ0' y₀]; linarith [hle y₀]⟩ hΘs'
  -- a strict point
  by_contra hneq
  have hstrict : ∃ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, Θ X < Θ' X := by
    by_contra hno
    push Not at hno
    have heq : EqOn Θ Θ' (Ω ×ˢ Ioo 0 1) := fun X hX =>
      le_antisymm (hΘΘ' X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩) (hno X hX)
    have hcl : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure (Ω ×ˢ Ioo 0 1) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one]
    have hsub : closure Ω ×ˢ Icc (0 : ℝ) 1 ⊆ closure Ω ×ˢ univ :=
      prod_mono subset_rfl (subset_univ _)
    have heq' := heq.of_subset_closure (hΘc.mono hsub) (hΘc'.mono hsub)
      (prod_mono subset_closure Ioo_subset_Icc_self) hcl
    apply hneq
    ext y
    rw [← hΘ0 y, ← hΘ0' y]
    exact heq' ⟨y.2, le_rfl, zero_le_one⟩
  obtain ⟨X₀, hX₀, hlt⟩ := hstrict
  have hc₁ : ContinuousOn (fun X => σ 0 * (m X - Θ' X)) (closure Ω ×ˢ Icc 0 1) :=
    (continuousOn_const.mul (hc.cont.sub hΘc')).mono (prod_mono subset_rfl (subset_univ _))
  have hc₂ : ContinuousOn (fun X => σ 0 * (m X - Θ X)) (closure Ω ×ˢ univ) :=
    continuousOn_const.mul (hc.cont.sub hΘc)
  have h := isTauEig_lt_of_potential hΩ hc₁ hc₂ (fun x _ t => by simp only [hc.per, hΘp])
    one_pos hd e2 e1 (fun X hX => mul_le_mul_of_nonneg_left (by
      linarith [hΘΘ' X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩]) hσ0.le)
    ⟨X₀, hX₀, mul_lt_mul_of_pos_left (by linarith) hσ0⟩
  exact lt_irrefl _ h

/-- **Axis fixed points lie below the maximal state.** -/
theorem fix_le_upper (hc : CompCoef Ω σ m) {θ θp : C(closure Ω, ℝ)}
    (hθ : (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D) (hfix : P.pmap σ m ![θ, 0] = ![θ, 0])
    {M : ℝ} (hM : 0 ≤ M) (hθM : ∀ y, θ y ≤ M)
    (hlim : Tendsto (fun n => (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0]) atTop
      (𝓝 ![θp, 0])) : ∀ y, θ y ≤ θp y := by
  intro y
  have hxMD := P.const_axis_mem_D (Ω := Ω) hM
  have hdom := P.iter_le_of_le hc hxMD hθ (by simp) (fun z => by simpa using hθM z)
  have ht : Tendsto (fun n => (P.pmap σ m)^[n] ![ContinuousMap.const (closure Ω) M, 0] 0 y)
      atTop (𝓝 (θp y)) := by
    have := ((continuous_eval_const y).tendsto _).comp
      (((continuous_apply 0).tendsto _).comp hlim)
    simpa [Function.comp_def] using this
  refine ge_of_tendsto' ht fun n => ?_
  have h := hdom n y
  rwa [Function.iterate_fixed hfix n] at h

/-- **Uniqueness of the positive periodic state of the logistic equation** (`σ_0 > 0`). -/
theorem fix_unique (hΩ : IsSmoothConnectedDomain Ω) (hd : 0 < d 0) (hσ0 : 0 < σ 0)
    (hc : CompCoef Ω σ m) {θ₁ θ₂ : C(closure Ω, ℝ)}
    (hθ₁ : (![θ₁, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hθ₂ : (![θ₂, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D)
    (hfix₁ : P.pmap σ m ![θ₁, 0] = ![θ₁, 0]) (hfix₂ : P.pmap σ m ![θ₂, 0] = ![θ₂, 0])
    (hne₁ : θ₁ ≠ 0) (hne₂ : θ₂ ≠ 0) : θ₁ = θ₂ := by
  have := P.compactSpace
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc ![θ₁, θ₂]
  obtain ⟨θp, hθpD, hθpfix, -, hlim, -⟩ := P.exists_upper_fix hc hR0 hmR
  have h1 := P.fix_le_upper hc hθ₁ hfix₁ hR0
    (fun y => (le_abs_self _).trans (by simpa using hxR 0 y)) hlim
  have h2 := P.fix_le_upper hc hθ₂ hfix₂ hR0
    (fun y => (le_abs_self _).trans (by simpa using hxR 1 y)) hlim
  rw [P.eq_of_fix_le hΩ hd hσ0 hc hθ₁ hθpD hfix₁ hθpfix hne₁ h1,
    P.eq_of_fix_le hΩ hd hσ0 hc hθ₂ hθpD hfix₂ hθpfix hne₂ h2]

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
