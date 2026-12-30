/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.Shift
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.SmoothBound

/-!
# Changing the exponent `q` (internal)

* `IsW12pSobolev.mono_exp`: Krylov's `W^{1,2}_{p₂}(Ω) ⊆ W^{1,2}_{p₁}(Ω)` for `p₁ ≤ p₂` on sets of
  finite measure.
* `liftSet_mono_q`: `liftSet … q T ⊆ liftSet … q₀ T` for `1 ≤ q₀ ≤ q`.
* `periodOp_coherent`: on `closure (liftSet … q T)`, the period maps for `q` and `q₀` agree (both
  are the time-`T` value of the same solution on the dense set `liftSet … q T`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ENNReal NNReal

section Exp

variable {α E : Type*} [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup E]

theorem tendsto_eLpNorm_mono_exp [IsFiniteMeasure μ] {p₁ p₂ : ℝ≥0∞} (hp1 : 0 < p₁)
    (hp2 : p₂ ≠ ∞) (h : p₁ ≤ p₂) {f : ℕ → α → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (ht : Tendsto (fun n => eLpNorm (f n) p₂ μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (f n) p₁ μ) atTop (𝓝 0) := by
  set C := μ univ ^ (1 / p₁.toReal - 1 / p₂.toReal) with hC
  have hp1t : 0 < p₁.toReal := ENNReal.toReal_pos hp1.ne' (ne_top_of_le_ne_top hp2 h)
  have hle : p₁.toReal ≤ p₂.toReal := ENNReal.toReal_mono hp2 h
  have hexp : 0 ≤ 1 / p₁.toReal - 1 / p₂.toReal := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le hp1t hle
  have hCfin : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hexp (measure_ne_top μ univ)
  have hub : Tendsto (fun n => eLpNorm (f n) p₂ μ * C) atTop (𝓝 0) := by
    simpa using ENNReal.Tendsto.mul_const ht (Or.inr hCfin)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub (fun _ => bot_le)
    fun n => eLpNorm_le_eLpNorm_mul_rpow_measure_univ h (hf n)

end Exp

variable {N : ℕ}

/-- **Exponent monotonicity of `W^{1,2}_p`** on sets of finite measure. -/
theorem IsW12pSobolev.mono_exp {p₁ p₂ : ℝ≥0∞} (hp1 : 0 < p₁) (hp2 : p₂ ≠ ∞) (h : p₁ ≤ p₂)
    {Ω : Set (ℝ × (Fin N → ℝ))} [IsFiniteMeasure (volume.restrict Ω)]
    {u ut : ℝ × (Fin N → ℝ) → ℂ} {ux : Fin N → ℝ × (Fin N → ℝ) → ℂ}
    {uxx : Fin N → Fin N → ℝ × (Fin N → ℝ) → ℂ} (hu : IsW12pSobolev p₂ Ω u ut ux uxx) :
    IsW12pSobolev p₁ Ω u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  refine ⟨h1.mono_exponent h, h2.mono_exponent h, fun i => (h3 i).mono_exponent h,
    fun i j => (h4 i j).mono_exponent h, v, vt, vx, vxx, hv,
    fun n => ⟨(hvL n).1.mono_exponent h, (hvL n).2.1.mono_exponent h,
      fun i => ((hvL n).2.2.1 i).mono_exponent h,
      fun i j => ((hvL n).2.2.2 i j).mono_exponent h⟩,
    tendsto_eLpNorm_mono_exp hp1 hp2 h (fun n => ((hvL n).1.sub h1).aestronglyMeasurable) c1,
    tendsto_eLpNorm_mono_exp hp1 hp2 h (fun n => ((hvL n).2.1.sub h2).aestronglyMeasurable) c2,
    fun i => tendsto_eLpNorm_mono_exp hp1 hp2 h
      (fun n => (((hvL n).2.2.1 i).sub (h3 i)).aestronglyMeasurable) (c3 i),
    fun i j => tendsto_eLpNorm_mono_exp hp1 hp2 h
      (fun n => (((hvL n).2.2.2 i j).sub (h4 i j)).aestronglyMeasurable) (c4 i j)⟩

/-- The Krylov cylinder `(0, T) × Ω` has finite measure for bounded `Ω`. -/
theorem volume_cyl_ne_top {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) (T : ℝ) :
    volume (parabolicCyl Ω (0 : ℝ) ∩ {z : ℝ × (Fin N → ℝ) | z.1 < T}) ≠ ∞ := by
  have hQm := measurableSet_cyl hΩ T
  have h1 : volume (toTimeFirst ⁻¹' (parabolicCyl Ω (0 : ℝ) ∩
      {z : ℝ × (Fin N → ℝ) | z.1 < T})) = volume (parabolicCyl Ω (0 : ℝ) ∩
        {z : ℝ × (Fin N → ℝ) | z.1 < T}) :=
    measurePreserving_toTimeFirst.measure_preimage hQm.nullMeasurableSet
  rw [← h1, preimage_toTimeFirst_cyl, Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)

/-- **`liftSet` decreases in `q`.** -/
theorem liftSet_mono_q {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {β : Fin N → ℝ × (Fin N → ℝ) → ℝ}
    {γ : ℝ × (Fin N → ℝ) → ℝ} {q₀ q T : ℝ} (h0 : 1 ≤ q₀) (hqq : q₀ ≤ q) :
    liftSet Ω β γ q T ≤ liftSet Ω β γ q₀ T := fun u₀ hu₀ => by
  obtain ⟨v, vt, vx, vxx, V, hL, hV0⟩ := mem_liftSet.1 hu₀
  have : IsFiniteMeasure (volume.restrict (parabolicCyl Ω (0 : ℝ) ∩
      {z : ℝ × (Fin N → ℝ) | z.1 < T})) :=
    isFiniteMeasure_restrict.2 (volume_cyl_ne_top hΩ hΩb T)
  refine mem_liftSet.2 ⟨v, vt, vx, vxx, V, ⟨?_, hL.cont, hL.ae, hL.bc⟩, hV0⟩
  exact IsW12pSobolev.mono_exp (ENNReal.ofReal_pos.2 (by linarith)) ENNReal.ofReal_ne_top
    (ENNReal.ofReal_le_ofReal hqq) hL.sob

variable {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q q₀ T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

variable [CompactSpace (closure Ω)]

/-- **The period maps for two exponents agree** on the smaller closure. -/
theorem periodOp_coherent
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p c p0)
    (S₀ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q₀ T lam Λ k a b p c p0)
    (hle : liftSet Ω β γ q T ≤ liftSet Ω β γ q₀ T) (y : absSpace (liftSet Ω β γ q T)) :
    periodOp S y = periodOp S₀ ⟨y, Submodule.topologicalClosure_mono hle y.2⟩ := by
  refine (denseRange_absIncl _).induction_on y (isClosed_eq (periodOp S).continuous
    ((periodOp S₀).continuous.comp (continuous_subtype_val.subtype_mk _))) fun u₀ => ?_
  have e : (⟨(absIncl (liftSet Ω β γ q T) u₀ : C(closure Ω, ℝ)),
      Submodule.topologicalClosure_mono hle (absIncl (liftSet Ω β γ q T) u₀).2⟩ :
        absSpace (liftSet Ω β γ q₀ T)) = absIncl _ ⟨u₀, hle u₀.2⟩ := rfl
  rw [e, periodOp_coe, periodOp_coe]
  obtain ⟨-, -, -, -, -, U, -, -, -, -, -, -, hsol, h0, -⟩ := S.lift_solution u₀.2
  ext x
  rw [liftOp_apply S u₀ hsol (fun x => h0 x) x,
    liftOp_apply S₀ ⟨u₀, hle u₀.2⟩ hsol (fun x => h0 x) x]

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
