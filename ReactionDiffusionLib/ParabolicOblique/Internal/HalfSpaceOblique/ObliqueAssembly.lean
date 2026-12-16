/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueSliceEq
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.HessianNorm

/-!
# Combining the bounds of the oblique half-space estimate (Steps 3 and 5)

Conditional lemma (`oblique_estimate_of_steps`). Let `u ∈ W^{1,2}_p(Ω)` (Krylov, Definition
2.2.1; `Ω` open, `p ≥ 1`), `ℓ = e_k + m` with `m^k = 0`, `a = a(t)` with `|a^{kk}| ≤ K` and
`t ↦ a^{kk}(t)` measurable, `V_i = D_i D_ℓ u` (`obliqueVFun`),
`res = u_t + a^{ij} D_{ij} u − λu` and `tan = u_t + T^{ij} D_{ij} u − λu` (`obliqueTanResid`).
Assume the two analytic inputs of Krylov's proof of Lemma 9.3.4 (parabolic version), as explicit
hypotheses:
* (Step 2, Dirichlet problem for `D_ℓ u`) `‖V_i‖ ≤ N₂ ‖res‖` for all `i`;
* (Step 4, slice estimate) `‖u_t‖, λ‖u‖, ‖D_{ij} u‖ ≤ N₄ ‖tan‖` for `i, j ≠ k`.
Then `‖u_t‖ + ‖D²u‖ + λ‖u‖ ≤ N ‖res‖` (norms in `L_p(Ω)`), with the explicit constant
`N = obliqueAssemblyConst d K m N₂ N₄` (finite when `N₂, N₄` are).

Proof: `tan = res − a^{kk}(V_k − ∑ m^j V_j)` (`ae_resid_eq_tan`), so `‖tan‖ ≤ g ‖res‖`; the
tangential second derivatives are bounded by Step 4; `D_k D_j u = V_j − ∑_i m^i D_i D_j u`
(`oblique_X_row`), `D_j D_k u = D_k D_j u` (`IsW12pSobolev.uxx_symm`) and
`D_k D_k u = V_k − ∑ m^j V_j + ∑ m^i m^j D_i D_j u` (`oblique_X_kk`) give the rest.
No hypothesis on `a^{kj}` is needed here; `a^{kj} = 0` (`j ≠ k`) is what makes Step 4 a
tangential estimate.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem eLpNorm_sum_const_mul_le {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (s : Finset ι) (c : ι → ℂ) (g : ι → X → ℂ) :
    eLpNorm (fun z => ∑ i ∈ s, c i * g i z) p μ ≤ ∑ i ∈ s, ‖c i‖ₑ * eLpNorm (g i) p μ := by
  have e : (fun z => ∑ i ∈ s, c i * g i z) = ∑ i ∈ s, c i • g i := by
    funext z; simp [Finset.sum_apply]
  rw [e]
  exact (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => (eLpNorm_const_smul _ _ _ _).le)

theorem sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i ^ 2) ≤ ∑ i ∈ s, f i := by
  rw [Real.sqrt_le_left (Finset.sum_nonneg fun i _ => hf i)]
  exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ => hf i

theorem hessNorm_le_sum {X : Type*} (uxx : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm uxx z ≤ ∑ i, ∑ j, ‖uxx i j z‖ := by
  unfold hessNorm
  calc Real.sqrt (∑ i, ∑ j, ‖uxx i j z‖ ^ 2)
      ≤ Real.sqrt (∑ i, (∑ j, ‖uxx i j z‖) ^ 2) := by
        gcongr with i
        exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => norm_nonneg _
    _ ≤ ∑ i, ∑ j, ‖uxx i j z‖ :=
        sqrt_sum_sq_le_sum _ _ fun i => Finset.sum_nonneg fun j _ => norm_nonneg _

/-- `M = ∑_i |m^i|`. -/
noncomputable def mSum (m : Fin d → ℝ) : ℝ≥0∞ := ∑ i, ‖(m i : ℂ)‖ₑ

/-- The constant of `oblique_estimate_of_steps`. -/
noncomputable def obliqueAssemblyConst (d : ℕ) (K : ℝ≥0) (m : Fin d → ℝ) (N₂ N₄ : ℝ≥0∞) :
    ℝ≥0∞ :=
  2 * N₄ * (1 + K * (1 + mSum m) * N₂) +
    (d : ℝ≥0∞) ^ 2 * ((1 + mSum m) * N₂ + (1 + mSum m) ^ 2 * N₄ * (1 + K * (1 + mSum m) * N₂))

theorem mSum_ne_top (m : Fin d → ℝ) : mSum m ≠ ∞ :=
  ENNReal.sum_ne_top.2 fun _ _ => eNorm_ne_top

theorem obliqueAssemblyConst_ne_top (d : ℕ) (K : ℝ≥0) (m : Fin d → ℝ) {N₂ N₄ : ℝ≥0∞}
    (h₂ : N₂ ≠ ∞) (h₄ : N₄ ≠ ∞) : obliqueAssemblyConst d K m N₂ N₄ ≠ ∞ := by
  have hM := mSum_ne_top m
  unfold obliqueAssemblyConst
  apply ENNReal.add_ne_top.2
  constructor <;> finiteness

/-- **Steps 3 and 5 of the oblique estimate, conditional on Steps 2 and 4.** -/
theorem oblique_estimate_of_steps {p : ℝ≥0∞} (hp : 1 ≤ p) {Ω : Set (ℝ × (Fin d → ℝ))}
    (hΩ : IsOpen Ω) {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    {k : Fin d} {m : Fin d → ℝ} (hmk : m k = 0) {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {K : ℝ≥0}
    (haM : AEStronglyMeasurable (fun z : ℝ × (Fin d → ℝ) => (a z.1 k k : ℂ))
      (volume.restrict Ω))
    (haK : ∀ t, |a t k k| ≤ K) (lam : ℝ) {N₂ N₄ : ℝ≥0∞}
    (h2 : ∀ i, eLpNorm (obliqueVFun k m uxx i) p (volume.restrict Ω) ≤
      N₂ * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p (volume.restrict Ω))
    (h4t : eLpNorm ut p (volume.restrict Ω) ≤
      N₄ * eLpNorm (obliqueTanResid k m a lam u ut uxx) p (volume.restrict Ω))
    (h4u : ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
      N₄ * eLpNorm (obliqueTanResid k m a lam u ut uxx) p (volume.restrict Ω))
    (h4x : ∀ i j, i ≠ k → j ≠ k → eLpNorm (uxx i j) p (volume.restrict Ω) ≤
      N₄ * eLpNorm (obliqueTanResid k m a lam u ut uxx) p (volume.restrict Ω)) :
    eLpNorm ut p (volume.restrict Ω) + eLpNorm (hessNorm uxx) p (volume.restrict Ω) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict Ω) ≤
      obliqueAssemblyConst d K m N₂ N₄ *
        eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p (volume.restrict Ω) := by
  set μ := volume.restrict Ω with hμ
  set H := eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p μ with hH
  set G := eLpNorm (obliqueTanResid k m a lam u ut uxx) p μ with hG
  set V := obliqueVFun k m uxx with hV
  set M := mSum m with hM
  set W : ℝ × (Fin d → ℝ) → ℂ := V k - fun z => ∑ j, (m j : ℂ) * V j z with hW
  have hmeas : ∀ i j, AEStronglyMeasurable (uxx i j) μ := fun i j =>
    (hu.2.2.2.1 i j).aestronglyMeasurable
  have hVm : ∀ i, AEStronglyMeasurable (V i) μ := fun i => by
    simp only [hV]
    unfold obliqueVFun obliqueV
    exact (hmeas k i).add (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      aestronglyMeasurable_const.mul (hmeas j i))
  have hWm : AEStronglyMeasurable W μ :=
    (hVm k).sub (Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      aestronglyMeasurable_const.mul (hVm j))
  have hsym : ∀ᵐ z ∂μ, ∀ i j, uxx i j z = uxx j i z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => IsW12pSobolev.uxx_symm hp hΩ hu i j
  -- `‖W‖ ≤ (1 + M) N₂ H`
  have hWb : eLpNorm W p μ ≤ (1 + M) * N₂ * H := by
    calc eLpNorm W p μ ≤ eLpNorm (V k) p μ + ∑ j, ‖(m j : ℂ)‖ₑ * eLpNorm (V j) p μ :=
          (eLpNorm_sub_le hp).trans (add_le_add le_rfl (eLpNorm_sum_const_mul_le hp _ _ _))
      _ ≤ N₂ * H + ∑ j, ‖(m j : ℂ)‖ₑ * (N₂ * H) := by
          gcongr with j
          · exact h2 k
          · exact h2 j
      _ = (1 + M) * N₂ * H := by
          rw [← Finset.sum_mul, hM, mSum]; ring
  -- `‖tan‖ ≤ (1 + K (1 + M) N₂) H`
  have hGb : G ≤ (1 + K * (1 + M) * N₂) * H := by
    have he : obliqueTanResid k m a lam u ut uxx =ᵐ[μ]
        (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) -
          fun z => (a z.1 k k : ℂ) * W z := by
      filter_upwards [ae_resid_eq_tan hp hΩ hu k m a lam] with z hz
      simp only [Pi.sub_apply, hz, hW, hV]
      ring
    have hb : eLpNorm (fun z => (a z.1 k k : ℂ) * W z) p μ ≤ (K : ℝ≥0∞) * eLpNorm W p μ := by
      have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (f := fun z => (a z.1 k k : ℂ) * W z)
        (haM.mul hWm) (c := (K : ℝ)) (g := W)
        (Eventually.of_forall fun z => by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (haK z.1) (norm_nonneg _)) p
      simpa using h
    calc G = eLpNorm ((fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) -
          fun z => (a z.1 k k : ℂ) * W z) p μ := eLpNorm_congr_ae he
      _ ≤ H + (K : ℝ≥0∞) * eLpNorm W p μ := (eLpNorm_sub_le hp).trans (add_le_add le_rfl hb)
      _ ≤ H + (K : ℝ≥0∞) * ((1 + M) * N₂ * H) := by gcongr
      _ = (1 + K * (1 + M) * N₂) * H := by ring
  set g := 1 + (K : ℝ≥0∞) * (1 + M) * N₂ with hg
  set E := (1 + M) * N₂ + (1 + M) ^ 2 * N₄ * g with hE
  have hB : N₄ * G ≤ N₄ * g * H := by
    calc N₄ * G ≤ N₄ * (g * H) := by gcongr
      _ = N₄ * g * H := by ring
  -- masked tangential sums
  have hmask : ∀ i j, j ≠ k → ‖(m i : ℂ)‖ₑ * eLpNorm (uxx i j) p μ ≤
      ‖(m i : ℂ)‖ₑ * (N₄ * G) := fun i j hj => by
    by_cases hi : i = k
    · subst hi; simp [hmk]
    · exact mul_le_mul' le_rfl (h4x i j hi hj)
  have hrow : ∀ j, j ≠ k → eLpNorm (uxx k j) p μ ≤ N₂ * H + M * (N₄ * G) := fun j hj => by
    have he : uxx k j = V j - fun z => ∑ i, (m i : ℂ) * uxx i j z := by
      funext z
      exact oblique_X_row k (fun i => (m i : ℂ)) (fun a' b => uxx a' b z) j
    rw [he]
    calc eLpNorm (V j - fun z => ∑ i, (m i : ℂ) * uxx i j z) p μ
        ≤ eLpNorm (V j) p μ + ∑ i, ‖(m i : ℂ)‖ₑ * eLpNorm (uxx i j) p μ :=
          (eLpNorm_sub_le hp).trans (add_le_add le_rfl (eLpNorm_sum_const_mul_le hp _ _ _))
      _ ≤ N₂ * H + ∑ i, ‖(m i : ℂ)‖ₑ * (N₄ * G) :=
          add_le_add (h2 j) (Finset.sum_le_sum fun i _ => hmask i j hj)
      _ = N₂ * H + M * (N₄ * G) := by rw [← Finset.sum_mul, hM, mSum]
  have hkk : eLpNorm (uxx k k) p μ ≤ (1 + M) * N₂ * H + M ^ 2 * (N₄ * G) := by
    have he : uxx k k =ᵐ[μ] W + fun z => ∑ i, (m i : ℂ) * ∑ j, (m j : ℂ) * uxx i j z := by
      filter_upwards [hsym] with z hz
      have h := oblique_X_kk k (fun i => (m i : ℂ)) (fun a' b => uxx a' b z) hz
      simp only [Pi.add_apply, Pi.sub_apply, hW, hV, obliqueVFun]
      rw [h]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    have hin : ∀ i, eLpNorm (fun z => ∑ j, (m j : ℂ) * uxx i j z) p μ ≤
        M * (N₄ * G) ∨ i = k := fun i => by
      by_cases hi : i = k
      · exact Or.inr hi
      refine Or.inl ((eLpNorm_sum_const_mul_le hp _ _ _).trans ?_)
      calc ∑ j, ‖(m j : ℂ)‖ₑ * eLpNorm (uxx i j) p μ ≤ ∑ j, ‖(m j : ℂ)‖ₑ * (N₄ * G) :=
            Finset.sum_le_sum fun j _ => by
              by_cases hj : j = k
              · subst hj; simp [hmk]
              · exact mul_le_mul' le_rfl (h4x i j hi hj)
        _ = M * (N₄ * G) := by rw [← Finset.sum_mul, hM, mSum]
    rw [eLpNorm_congr_ae he]
    calc eLpNorm (W + fun z => ∑ i, (m i : ℂ) * ∑ j, (m j : ℂ) * uxx i j z) p μ
        ≤ eLpNorm W p μ + ∑ i, ‖(m i : ℂ)‖ₑ *
            eLpNorm (fun z => ∑ j, (m j : ℂ) * uxx i j z) p μ :=
          (eLpNorm_add_le hp).trans (add_le_add le_rfl (eLpNorm_sum_const_mul_le hp _ _ _))
      _ ≤ (1 + M) * N₂ * H + ∑ i, ‖(m i : ℂ)‖ₑ * (M * (N₄ * G)) := by
          refine add_le_add hWb (Finset.sum_le_sum fun i _ => ?_)
          rcases hin i with h | h
          · exact mul_le_mul' le_rfl h
          · subst h; simp [hmk]
      _ = (1 + M) * N₂ * H + M ^ 2 * (N₄ * G) := by
          rw [← Finset.sum_mul, hM, mSum]; ring
  -- every entry is bounded by `E H`
  have hM1 : M ≤ (1 + M) ^ 2 := by
    calc M ≤ 1 + M := le_add_self
      _ = (1 + M) * 1 := (mul_one _).symm
      _ ≤ (1 + M) * (1 + M) := mul_le_mul' le_rfl le_self_add
      _ = (1 + M) ^ 2 := (sq _).symm
  have hM2 : M ^ 2 ≤ (1 + M) ^ 2 := by gcongr; exact le_add_self
  have hone : 1 ≤ (1 + M) ^ 2 := by
    calc (1 : ℝ≥0∞) = 1 ^ 2 := (one_pow 2).symm
      _ ≤ (1 + M) ^ 2 := by gcongr; exact le_self_add
  have hN2 : N₂ ≤ (1 + M) * N₂ := le_mul_of_one_le_left' le_self_add
  have hentry : ∀ i j, eLpNorm (uxx i j) p μ ≤ E * H := by
    have hBH : ∀ c : ℝ≥0∞, c ≤ (1 + M) ^ 2 → c * (N₄ * G) ≤ (1 + M) ^ 2 * N₄ * g * H :=
      fun c hc => by
        calc c * (N₄ * G) ≤ (1 + M) ^ 2 * (N₄ * g * H) := mul_le_mul' hc hB
          _ = (1 + M) ^ 2 * N₄ * g * H := by ring
    have hEH : E * H = (1 + M) * N₂ * H + (1 + M) ^ 2 * N₄ * g * H := by rw [hE]; ring
    have hrowE : ∀ j, j ≠ k → eLpNorm (uxx k j) p μ ≤ E * H := fun j hj => by
      rw [hEH]
      refine (hrow j hj).trans (add_le_add ?_ (hBH M hM1))
      exact mul_le_mul' hN2 le_rfl
    intro i j
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst hi; subst hj
      rw [hEH]
      exact hkk.trans (add_le_add le_rfl (hBH _ hM2))
    · subst hi; exact hrowE j hj
    · subst hj
      rw [eLpNorm_congr_ae (IsW12pSobolev.uxx_symm hp hΩ hu i j)]
      exact hrowE i hi
    · rw [hEH]
      calc eLpNorm (uxx i j) p μ ≤ 1 * (N₄ * G) := by rw [one_mul]; exact h4x i j hi hj
        _ ≤ (1 + M) ^ 2 * N₄ * g * H := hBH 1 hone
        _ ≤ _ := le_add_self
  -- the Hessian
  have hhess : eLpNorm (hessNorm uxx) p μ ≤ (d : ℝ≥0∞) ^ 2 * (E * H) := by
    have hm : AEStronglyMeasurable (hessNorm uxx) μ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
        fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hmeas i j).norm.pow 2))
    calc eLpNorm (hessNorm uxx) p μ ≤ eLpNorm (fun z => ∑ i, ∑ j, ‖uxx i j z‖) p μ :=
          eLpNorm_mono_real hm fun z => by
            have h0 : 0 ≤ hessNorm uxx z := Real.sqrt_nonneg _
            rw [Real.norm_eq_abs, abs_of_nonneg h0]
            exact hessNorm_le_sum uxx z
      _ ≤ ∑ i, ∑ j, eLpNorm (uxx i j) p μ := by
          have e : (fun z => ∑ i, ∑ j, ‖uxx i j z‖) = ∑ i, ∑ j, fun z => ‖uxx i j z‖ := by
            funext z; simp [Finset.sum_apply]
          rw [e]
          refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (eLpNorm_sum_le hp).trans (Finset.sum_le_sum fun j _ => ?_)
          exact (eLpNorm_norm (uxx i j) (hmeas i j)).le
      _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, E * H :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
      _ = (d : ℝ≥0∞) ^ 2 * (E * H) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          ring
  calc eLpNorm ut p μ + eLpNorm (hessNorm uxx) p μ + ENNReal.ofReal lam * eLpNorm u p μ
      ≤ N₄ * g * H + (d : ℝ≥0∞) ^ 2 * (E * H) + N₄ * g * H :=
        add_le_add (add_le_add (h4t.trans hB) hhess) (h4u.trans hB)
    _ = obliqueAssemblyConst d K m N₂ N₄ * H := by
        rw [obliqueAssemblyConst, ← hM, ← hg, ← hE]; ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
