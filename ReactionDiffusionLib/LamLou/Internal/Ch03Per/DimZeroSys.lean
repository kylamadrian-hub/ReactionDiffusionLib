/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.OdeSys
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.DimZeroUniq

/-!
# Solutions of the cooperative system when `N = 0` (internal)

* `strongSol_dim_zero'`: a function of time, `C¹` on `(s₀, s₁)` with derivative continuous on
  `[s₀, s₁]`, is a strong solution on `Q ⊆ ℝ⁰ × [s₀, s₁]` (`interior Q ⊆ ℝ⁰ × (s₀, s₁)`); the
  local version of `Ch02Eig.strongSol_dim_zero`.
* `exists_ode_cooperative`: for `A : ℝ → Matrix` continuous with `|A| ≤ M` and `A_{kℓ} ≥ 0`
  (`k ≠ ℓ`) on `[0, b]`, every `y` has a solution `g` of `g' = A g` on `(0, b)`, continuous on
  `[0, b]`, `g(0) = y`, with `g(t) ≥ e^{−M t} y` if `y ≥ 0` (`g = e^{−M t} h`, `h' = (A + M) h`,
  `exists_ode_sol`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.strongSol_dim_zero'`
* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_ode_cooperative`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti Matrix

/-- **A function of time is a strong solution for `N = 0`** (local version). -/
theorem strongSol_dim_zero' {Q : Set (EuclideanSpace ℝ (Fin 0) × ℝ)} (hQ : MeasurableSet Q)
    (hQf : volume Q ≠ ⊤) {s₀ s₁ : ℝ} (hQt : Q ⊆ univ ×ˢ Icc s₀ s₁)
    (hQi : interior Q ⊆ univ ×ˢ Ioo s₀ s₁) {q : ℝ}
    {a : EuclideanSpace ℝ (Fin 0) × ℝ → Matrix (Fin 0) (Fin 0) ℝ}
    {b : EuclideanSpace ℝ (Fin 0) × ℝ → EuclideanSpace ℝ (Fin 0)}
    {c f : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ} {g g' : ℝ → ℝ}
    (hg : ∀ t ∈ Ioo s₀ s₁, HasDerivAt g (g' t) t) (hgc : ContinuousOn g (Icc s₀ s₁))
    (hg'c : ContinuousOn g' (Icc s₀ s₁)) (hf : ∀ X ∈ Q, f X = g' X.2 - c X * g X.2) :
    LamLou.IsParabolicStrongSolution q Q a b c f (fun X => g X.2) := by
  have : IsFiniteMeasure (volume.restrict Q) := isFiniteMeasure_restrict.2 hQf
  have hb : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc s₀ s₁) →
      MemLp (fun X : EuclideanSpace ℝ (Fin 0) × ℝ => ((h X.2 : ℝ) : ℂ)) (ENNReal.ofReal q)
        (volume.restrict Q) := fun {h} hh => by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
    have hc : ContinuousOn (fun X : EuclideanSpace ℝ (Fin 0) × ℝ => ((h X.2 : ℝ) : ℂ)) Q :=
      Complex.continuous_ofReal.comp_continuousOn
        (hh.comp continuous_snd.continuousOn fun X hX => (hQt hX).2)
    refine MemLp.of_bound (hc.aestronglyMeasurable hQ) M ?_
    filter_upwards [ae_restrict_mem hQ] with X hX
    rw [Complex.norm_real]
    exact hM _ (hQt hX).2
  have hint : ∀ {h : ℝ → ℝ}, ContinuousOn h (Icc s₀ s₁) →
      LocallyIntegrableOn (fun X : EuclideanSpace ℝ (Fin 0) × ℝ => ((h X.2 : ℝ) : ℂ))
        (⟨interior Q, isOpen_interior⟩ : TopologicalSpace.Opens _) volume := fun {h} hh => by
    have hc : ContinuousOn (fun X : EuclideanSpace ℝ (Fin 0) × ℝ => ((h X.2 : ℝ) : ℂ))
        (interior Q) :=
      Complex.continuous_ofReal.comp_continuousOn
        (hh.comp continuous_snd.continuousOn fun X hX => Ioo_subset_Icc_self (hQi hX).2)
    exact hc.locallyIntegrableOn isOpen_interior.measurableSet
  refine ⟨fun X => g' X.2, fun i => i.elim0, fun i => i.elim0, ⟨hb hgc, fun i => i.elim0,
    fun i => i.elim0, hb hg'c, fun i => i.elim0, fun i => i.elim0, ?_⟩, ?_⟩
  · refine hasWeakLineDerivOn_of_hasLineDerivAt (hint hgc) (hint hg'c) fun X hX => ?_
    unfold HasLineDerivAt
    have hX2 := (hQi hX).2
    have h1 := (HasDerivAt.comp_const_add X.2 0
      (by simpa using hg X.2 hX2 : HasDerivAt g (g' X.2) (X.2 + 0))).ofReal_comp
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    simp [add_comm]
  · filter_upwards [ae_restrict_mem hQ] with X hX
    rw [hf X hX]
    simp

/-- **Cooperative linear ODE systems.** See the module docstring. -/
theorem exists_ode_cooperative {K : ℕ} {A : ℝ → Matrix (Fin K) (Fin K) ℝ} (hA : Continuous A)
    {M b : ℝ} (hb : 0 ≤ b) (hAb : ∀ s ∈ Icc 0 b, ∀ k l, |A s k l| ≤ M)
    (hAc : ∀ s ∈ Icc 0 b, ∀ k l, k ≠ l → 0 ≤ A s k l) (y : Fin K → ℝ) :
    ∃ g : ℝ → Fin K → ℝ, ContinuousOn g (Icc 0 b) ∧ g 0 = y ∧
      (∀ t ∈ Ioo 0 b, HasDerivAt g (A t *ᵥ g t) t) ∧
      ((∀ k, 0 ≤ y k) → ∀ t ∈ Icc 0 b, ∀ k, Real.exp (-M * t) * y k ≤ g t k) := by
  set B : ℝ → Matrix (Fin K) (Fin K) ℝ := fun s => A s + M • (1 : Matrix (Fin K) (Fin K) ℝ)
    with hBdef
  have hB : Continuous B := hA.add continuous_const
  have hBn : ∀ s ∈ Icc 0 b, ∀ k l, 0 ≤ B s k l := by
    intro s hs k l
    simp only [hBdef, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hkl : k = l
    · subst hkl
      simp only [↓reduceIte, mul_one]
      linarith [neg_abs_le (A s k k), hAb s hs k k]
    · simp only [hkl, ↓reduceIte, mul_zero, add_zero]
      exact hAc s hs k l hkl
  obtain ⟨h, hhc, hheq, hhpos⟩ := exists_ode_sol hB y (b := b)
  have hcont : ContinuousOn (fun s => B s *ᵥ h s) (Icc 0 b) := by
    refine continuousOn_pi.2 fun k => ?_
    simp only [Matrix.mulVec, dotProduct]
    exact continuousOn_finsetSum _ fun l _ =>
      ((continuous_apply l).comp ((continuous_apply k).comp hB)).continuousOn.mul
        ((continuous_apply l).comp_continuousOn hhc)
  have hhd : ∀ t ∈ Ioo 0 b, HasDerivAt h (B t *ᵥ h t) t := by
    intro t ht
    have hnhds : Icc 0 b ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have h1 : HasDerivAt (fun u => y + ∫ s in (0 : ℝ)..u, B s *ᵥ h s) (B t *ᵥ h t) t := by
      have := intervalIntegral.integral_hasDerivAt_right
        ((hcont.mono (by rw [uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)
          ).intervalIntegrable)
        ((hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        ((hcont.continuousAt hnhds))
      simpa using this.const_add y
    exact h1.congr_of_eventuallyEq (Filter.eventually_of_mem hnhds fun u hu => hheq u hu)
  refine ⟨fun t => Real.exp (-M * t) • h t, ?_, ?_, fun t ht => ?_, fun hy t ht k => ?_⟩
  · exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul hhc
  · simp [hheq 0 ⟨le_rfl, hb⟩]
  · have he : HasDerivAt (fun t => Real.exp (-M * t)) (-M * Real.exp (-M * t)) t := by
      have := ((hasDerivAt_id t).const_mul (-M)).exp
      simpa [mul_comm] using this
    refine (he.smul (hhd t ht)).congr_deriv ?_
    simp only [hBdef, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_smul]
    module
  · simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hhpos hBn hy t ht k) (Real.exp_pos _).le

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
