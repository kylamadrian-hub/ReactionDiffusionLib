/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKSolvAux

/-!
# Closedness of `W^{1,k+2}_2` and mollification of the equation

* `IsW1k2pSobolev.of_tendsto`: a limit, in every derivative, of elements of `W^{1,k+2}_2(Ω)` is in
  `W^{1,k+2}_2(Ω)` (diagonal choice of defining sequences; Krylov, Definition 2.2.1: "the space
  provided with the norm (1) becomes a Banach space").
* `xmol_parabolic_ae`: since `a = a(t)`, mollification in `x` commutes with `∂_t + L − λ`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

theorem finite_multiIdx_le (d m : ℕ) : {α : Fin d → ℕ | ∑ i, α i ≤ m}.Finite := by
  refine (Fintype.piFinset fun _ : Fin d => Finset.range (m + 1)).finite_toSet.subset
    fun α hα => ?_
  simp only [Fintype.coe_piFinset, Set.mem_pi, Set.mem_univ,
    Finset.coe_range, Set.mem_Iio, forall_const]
  intro i
  have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have h : ∑ i, α i ≤ m := hα
  omega

/-- `e(f − h) ≤ e(f − g) + e(g − h)` in `L_2`. -/
theorem eLpNorm_sub_le_add {μ : Measure (ℝ × (Fin d → ℝ))} (f g h : ℝ × (Fin d → ℝ) → ℂ) :
    eLpNorm (f - h) 2 μ ≤ eLpNorm (f - g) 2 μ + eLpNorm (g - h) 2 μ := by
  calc eLpNorm (f - h) 2 μ = eLpNorm ((f - g) + (g - h)) 2 μ := by congr 1; abel
    _ ≤ _ := eLpNorm_add_le (by norm_num)

/-- **Closedness of `W^{1,k+2}_2(ℝ^{d+1}_T)`.** -/
theorem _root_.ReactionDiffusionLib.Krylov.IsW1k2pSobolev.of_tendsto
    {k : ℕ} {D Dt : (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ}
    {Dn Dtn : ℕ → (Fin d → ℕ) → ℝ × (Fin d → ℝ) → ℂ}
    (hn : ∀ n, IsW1k2pSobolev 2 k (halfSpace d T) (Dn n) (Dtn n))
    (h1 : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k + 2 → MemLp (D α) 2 (volume.restrict (halfSpace d T)))
    (h2 : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → MemLp (Dt α) 2 (volume.restrict (halfSpace d T)))
    (hl1 : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k + 2 → Tendsto (fun n =>
      eLpNorm (Dn n α - D α) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0))
    (hl2 : ∀ α : Fin d → ℕ, ∑ i, α i ≤ k → Tendsto (fun n =>
      eLpNorm (Dtn n α - Dt α) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0)) :
    IsW1k2pSobolev 2 k (halfSpace d T) D Dt := by
  set ν := volume.restrict (halfSpace d T)
  choose v vt hv hvL hvtL hc hct using fun n => (hn n).2.2
  set ε : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (1 / ((n : ℝ) + 1))
  have hε0 : ∀ n, 0 < ε n := fun n => by
    simp only [ε, one_div, ENNReal.ofReal_pos, inv_pos]; positivity
  have hε : Tendsto ε atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  have hj : ∀ n, ∃ j, (∀ α ∈ {α : Fin d → ℕ | ∑ i, α i ≤ k + 2},
      eLpNorm (v n j α - Dn n α) 2 ν ≤ ε n) ∧
      ∀ α ∈ {α : Fin d → ℕ | ∑ i, α i ≤ k}, eLpNorm (vt n j α - Dtn n α) 2 ν ≤ ε n := by
    intro n
    have e1 := ((finite_multiIdx_le d (k + 2)).eventually_all (l := atTop)).2 fun α hα =>
      ENNReal.tendsto_nhds_zero.1 (hc n α hα) _ (hε0 n)
    have e2 := ((finite_multiIdx_le d k).eventually_all (l := atTop)).2 fun α hα =>
      ENNReal.tendsto_nhds_zero.1 (hct n α hα) _ (hε0 n)
    exact (e1.and e2).exists
  choose j hj1 hj2 using hj
  have conv : ∀ {A : ℕ → ℝ × (Fin d → ℝ) → ℂ} {B : ℕ → ℝ × (Fin d → ℝ) → ℂ}
      {C : ℝ × (Fin d → ℝ) → ℂ}, (∀ n, eLpNorm (A n - B n) 2 ν ≤ ε n) →
      Tendsto (fun n => eLpNorm (B n - C) 2 ν) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (A n - C) 2 ν) atTop (𝓝 0) := fun hA hB =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hε.add hB)
      (fun _ => zero_le) fun n => (eLpNorm_sub_le_add _ _ _).trans (add_le_add (hA n) le_rfl)
  exact ⟨h1, h2, fun n => v n (j n), fun n => vt n (j n), fun n => hv n (j n),
    fun n => hvL n (j n), fun n => hvtL n (j n),
    fun α hα => conv (fun n => hj1 n α hα) (hl1 α hα),
    fun α hα => conv (fun n => hj2 n α hα) (hl2 α hα)⟩

/-- **Mollification in `x` commutes with `∂_t + L − λ`** (`a` depends on `t` only). -/
theorem xmol_parabolic_ae (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) {u ut : ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : MemLp u 2 (volume.restrict (halfSpace d T)))
    (hut : MemLp ut 2 (volume.restrict (halfSpace d T)))
    (huxx : ∀ i j, MemLp (uxx i j) 2 (volume.restrict (halfSpace d T)))
    {g : (Fin d → ℝ) → ℝ} (hg : Continuous g) (hgs : HasCompactSupport g) :
    xmol (fun z => ut z + modelOp a uxx z - (lam : ℂ) * u z) g
      =ᵐ[volume.restrict (halfSpace d T)] fun z =>
        xmol ut g z + modelOp a (fun i j => xmol (uxx i j) g) z - (lam : ℂ) * xmol u g z := by
  have hall : ∀ᵐ z ∂volume.restrict (halfSpace d T), ∀ p : Fin d × Fin d,
      Integrable fun x => uxx p.1 p.2 (z.1, z.2 - x) * (g x : ℂ) :=
    ae_all_iff.2 fun p => ae_integrable_xmol (huxx p.1 p.2) hg hgs
  filter_upwards [ae_integrable_xmol hu hg hgs, ae_integrable_xmol hut hg hgs, hall]
    with z h1 h2 h3
  have hS : ∀ i, Integrable fun x => ∑ j, (a z.1 i j : ℂ) *
      (uxx i j (z.1, z.2 - x) * (g x : ℂ)) := fun i =>
    integrable_finsetSum _ fun j _ => (h3 (i, j)).const_mul _
  have e : (fun x => (ut (z.1, z.2 - x) + modelOp a uxx (z.1, z.2 - x) -
      (lam : ℂ) * u (z.1, z.2 - x)) * (g x : ℂ)) = fun x =>
      (ut (z.1, z.2 - x) * (g x : ℂ) + ∑ i, ∑ j, (a z.1 i j : ℂ) *
        (uxx i j (z.1, z.2 - x) * (g x : ℂ))) - (lam : ℂ) * (u (z.1, z.2 - x) * (g x : ℂ)) := by
    funext x
    simp only [modelOp, add_mul, sub_mul, Finset.sum_mul, mul_assoc]
  have hI : Integrable fun x => ut (z.1, z.2 - x) * (g x : ℂ) + ∑ i, ∑ j, (a z.1 i j : ℂ) *
      (uxx i j (z.1, z.2 - x) * (g x : ℂ)) := h2.add (integrable_finsetSum _ fun i _ => hS i)
  have hII : Integrable fun x => ∑ i, ∑ j, (a z.1 i j : ℂ) *
      (uxx i j (z.1, z.2 - x) * (g x : ℂ)) := integrable_finsetSum _ fun i _ => hS i
  simp only [xmol]
  rw [e, integral_sub hI (h1.const_mul _), integral_add h2 hII, integral_const_mul,
    integral_finsetSum _ fun i _ => hS i]
  simp only [modelOp]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (h3 (i, j)).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _

end ReactionDiffusionLib.Krylov.HigherK

end
