/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.Step2Weak
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddExt
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.StripLinear
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.OddSolution
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueEstimateStep2
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueShear

/-!
# Step 2 of the oblique model: the bound for `D_i D_ℓ u`

Our own result. Let `A` be a constant Chapter 4 coefficient with `A^{kj} = 0` (`j ≠ k`),
`λ > 0`, `1 < p < ∞`, `ℓ = e_k + m` with `m^k = 0`, and let `u ∈ W^{1,2}_p(ℝ × ℝ^{d+1})` be
invariant under the oblique reflection `R_ℓ` (the encoding of `D_ℓ u = 0` on `{x^k = 0}`). Then
`‖D_i D_ℓ u‖_{L_p(Q)} ≤ N₂ ‖u_t + A^{ij} D_{ij} u − λu‖_{L_p(Q)}`, `Q = {x^k > 0}`, with `N₂`
independent of `A`, `λ`, `u` (`oblique_step2_bot`).

Proof (Krylov's route for the oblique derivative problem): with `f` the residual, let `U_e`,
`U_o` be the solutions for the even / odd extensions of `f` (`HalfSpaceNeumannW12p`,
`exists_odd_solution`) and `V = D_k U_e + m^j D_j U_o`. Then `z = D_ℓ u − V` solves the
homogeneous equation weakly in `Q` (`integral_dir_mul_adjOp`) and vanishes on `{x^k = 0}` in the
averaged sense (`tendsto_strip_dir_of_invariant`, `tendsto_strip_tan_of_odd`,
`tendsto_strip_add`), so `z = 0` in `Q` (`ae_eq_zero_of_weak_eq_strip`); hence
`D_i D_ℓ u = D_i V` in `Q` (`ae_eq_dir_uxx₃`), which is bounded by Krylov's estimate.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

theorem memLp_modelOp_const {p : ℝ≥0∞} {μ : Measure (ℝ × (Fin d → ℝ))}
    (A : Matrix (Fin d) (Fin d) ℝ) {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (h : ∀ i j, MemLp (uxx i j) p μ) : MemLp (fun z => modelOp (fun _ => A) uxx z) p μ := by
  unfold modelOp
  exact memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => (h i j).const_mul _

theorem sum_single_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (k : ι) (X : ι → ℂ) :
    ∑ j, (((Pi.single k (1 : ℝ) : ι → ℝ) j : ℝ) : ℂ) * X j = X k := by
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [hj]
  · simp

/-- **Step 2: the bound for `D_i D_ℓ u`** (constant block-diagonal coefficients, `T = −∞`),
with the explicit constant `(1 + ∑ |m^j|) 2N`, `N` independent of `m`. -/
theorem oblique_step2_bot_unif {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin (d + 1)) :
    ∃ N : ℝ≥0, ∀ m : Fin (d + 1) → ℝ, m k = 0 → ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam →
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) ⊥)] u →
      ∀ i, eLpNorm (obliqueVFun k m uxx i) p (volume.restrict (neumannCyl k ⊥)) ≤
        (1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N) *
          eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
            (volume.restrict (neumannCyl k ⊥)) := by
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 (d + 1) hκ hp hp').1
  refine ⟨N, fun m hmk A hA hAk lam hlam u ut ux uxx hu hinv i => ?_⟩
  set ℓ : Fin (d + 1) → ℝ := Pi.single k 1 + m with hℓdef
  set Q : Set (ℝ × (Fin (d + 1) → ℝ)) := {x | 0 < x.2 k} with hQdef
  have hQm : MeasurableSet Q :=
    measurableSet_lt measurable_const ((measurable_pi_apply k).comp measurable_snd)
  have hQo : IsOpen Q := isOpen_lt continuous_const ((continuous_apply k).comp continuous_snd)
  have hak : ∀ t j, j ≠ k → (fun _ : ℝ => A) t k j = 0 := fun _ j hj => hAk j hj
  have hAb : ∀ j, j ≠ k → A k j = 0 ∧ A j k = 0 := fun j hj =>
    ⟨hAk j hj, by have := hA.2.1 0 j k; simp only at this; rw [this]; exact hAk j hj⟩
  obtain ⟨hex, hest⟩ := hN (fun _ => A) hA lam hlam ⊥
  have hNeu := halfSpaceNeumann_of_krylov hp hp' k hN (fun _ => A) hA hak lam hlam ⊥
  rw [neumannCyl_bot]
  rw [halfSpace_bot] at hu hinv
  rw [Measure.restrict_univ] at hinv
  set f : ℝ × (Fin (d + 1) → ℝ) → ℂ :=
    fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z with hfdef
  have hfU : MemLp f p (volume.restrict univ) :=
    ((memLp_modelOp_const A hu.2.2.2.1).add hu.2.1).sub (hu.1.const_mul _)
  have hf : MemLp f p (volume.restrict Q) := by
    have := hfU.restrict Q
    rwa [Measure.restrict_univ] at this
  have hf' : MemLp f p (volume.restrict (neumannCyl k ⊥)) := by rwa [neumannCyl_bot]
  -- the even and odd solutions
  obtain ⟨Ue, Uet, Uex, Uexx, hUe, heven, hUeQ, -⟩ := hNeu.1 f hf'
  have hestE := hNeu.2 Ue Uet Uex Uexx hUe heven
  obtain ⟨Uo, Uot, Uox, Uoxx, hUo, hodd, hUoQ, hestO⟩ :=
    exists_odd_solution hp k hA hak hex hest hf'
  rw [neumannCyl_bot] at hUeQ hUoQ hestE hestO
  rw [halfSpace_bot] at hUe heven hUo hodd hestO
  rw [Measure.restrict_univ] at heven hodd hestO
  -- the three first-order combinations
  set e : Fin (d + 1) → ℂ := fun j => ((Pi.single k (1 : ℝ) : Fin (d + 1) → ℝ) j : ℂ)
  set mc : Fin (d + 1) → ℂ := fun j => (m j : ℂ)
  set lc : Fin (d + 1) → ℂ := fun j => (ℓ j : ℂ)
  have hlc : ∀ j, lc j = e j + mc j := fun j => by simp [lc, e, mc, ℓ]
  set g1 : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => ∑ j, lc j * ux j x
  set g2 : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => ∑ j, e j * Uex j x
  set g3 : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => ∑ j, mc j * Uox j x
  set z : ℝ × (Fin (d + 1) → ℝ) → ℂ := fun x => g1 x - (g2 x + g3 x)
  have hmemU : ∀ {w wt : ℝ × (Fin (d + 1) → ℝ) → ℂ}
      {wx : Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ}
      {wxx : Fin (d + 1) → Fin (d + 1) → ℝ × (Fin (d + 1) → ℝ) → ℂ},
      IsW12pSobolev p univ w wt wx wxx → ∀ c : Fin (d + 1) → ℂ,
      MemLp (fun x => ∑ j, c j * wx j x) p volume := fun hw c => by
    have := memLp_finsetSum Finset.univ fun j _ => (hw.2.2.1 j).const_mul (c j)
    rwa [Measure.restrict_univ] at this
  have hg1 := hmemU hu lc
  have hg2 := hmemU hUe e
  have hg3 := hmemU hUo mc
  -- (h1): the weak equation for `z` in `Q`
  have h1 : ∀ ψ : ℝ × (Fin (d + 1) → ℝ) → ℝ, IsTestR ψ → tsupport ψ ⊆ Q →
      ∫ x in Q, z x * (adjOp A lam ψ x : ℂ) = 0 := fun ψ hψ hψQ => by
    have hA' := IsTestR.adjOp hψ A lam
    have hint : ∀ {g : ℝ × (Fin (d + 1) → ℝ) → ℂ}, MemLp g p volume →
        Integrable (fun x => g x * (adjOp A lam ψ x : ℂ)) volume := fun hg => by
      have := integrable_mul_test (Ω := univ) hp.le (by rwa [Measure.restrict_univ])
        hA'.continuous hA'.2
      rwa [Measure.restrict_univ] at this
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      have : adjOp A lam ψ x = 0 := by
        by_contra h; exact hx (hψQ (support_adjOp_subset A lam ψ h))
      simp [this]]
    have e1 := integral_dir_mul_adjOp hp.le hu A lam hQm (f := f)
      (Eventually.of_forall fun _ => rfl) lc hψ hψQ
    have e2 := integral_dir_mul_adjOp hp.le hUe A lam hQm hUeQ e hψ hψQ
    have e3 := integral_dir_mul_adjOp hp.le hUo A lam hQm hUoQ mc hψ hψQ
    have hsplit : ∫ x, z x * (adjOp A lam ψ x : ℂ) =
        (∫ x, g1 x * (adjOp A lam ψ x : ℂ)) -
          ((∫ x, g2 x * (adjOp A lam ψ x : ℂ)) + ∫ x, g3 x * (adjOp A lam ψ x : ℂ)) := by
      have hc : ∫ x, z x * (adjOp A lam ψ x : ℂ) = ∫ x, (g1 x * (adjOp A lam ψ x : ℂ) -
          (g2 x * (adjOp A lam ψ x : ℂ) + g3 x * (adjOp A lam ψ x : ℂ))) :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only [z]; ring)
      have i1 : Integrable (fun x => g1 x * (adjOp A lam ψ x : ℂ)) volume := hint hg1
      have i2 : Integrable (fun x => g2 x * (adjOp A lam ψ x : ℂ)) volume := hint hg2
      have i3 : Integrable (fun x => g3 x * (adjOp A lam ψ x : ℂ)) volume := hint hg3
      have i23 : Integrable (fun x => g2 x * (adjOp A lam ψ x : ℂ) +
          g3 x * (adjOp A lam ψ x : ℂ)) volume := i2.add i3
      rw [hc, integral_sub i1 i23, integral_add i2 i3]
    rw [hsplit, e1, e2, e3]
    have hs : ∑ j, lc j * (∫ x, f x * (dX ψ j x : ℂ)) =
        (∑ j, e j * (∫ x, f x * (dX ψ j x : ℂ))) + ∑ j, mc j * (∫ x, f x * (dX ψ j x : ℂ)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hlc j]; ring
    rw [hs]
    ring
  -- (h2): the averaged boundary condition for `z`
  have hg1Q := hg1.restrict Q
  have hg2Q := hg2.restrict Q
  have hg3Q := hg3.restrict Q
  have h2 : ∀ K : Set (ℝ × (Fin (d + 1) → ℝ)), IsCompact K →
      Tendsto (fun δ : ℝ => δ⁻¹ * ∫ x in Q ∩ (K ∩ {x | x.2 k ≤ 2 * δ}), ‖z x‖)
        (𝓝[>] 0) (𝓝 0) := fun K hK => by
    have hℓk : ℓ k ≠ 0 := by simp [ℓ, hmk]
    have t1 := tendsto_strip_dir_of_invariant k hp.le hℓk hu hinv K hK
    have heven' : (fun z => Ue (linX (obliqueRefl k (Pi.single k 1)) z)) =ᵐ[volume] Ue := by
      simp_rw [linX_obliqueRefl_single]; exact heven
    have hodd' : (fun z => Uo (linX (obliqueRefl k (Pi.single k 1)) z)) =ᵐ[volume] -Uo := by
      simp_rw [linX_obliqueRefl_single]; exact hodd
    have t2 := tendsto_strip_dir_of_invariant k hp.le (ℓ := Pi.single k 1) (by simp) hUe
      heven' K hK
    have t3 := tendsto_strip_tan_of_odd k hp.le hmk hUo hodd' K hK
    have t23 := tendsto_strip_add hp.le k hg2Q hg3Q K hK t2 t3 1 1
    simp only [one_mul] at t23
    have t := tendsto_strip_add hp.le k hg1Q (g₂ := fun x => g2 x + g3 x) (hg2Q.add hg3Q) K hK
      t1 t23 1 (-1)
    refine t.congr fun δ => ?_
    congr 2
    funext x
    simp only [z, one_mul, neg_one_mul, ← sub_eq_add_neg]
    rfl
  have hz0 := ae_eq_zero_of_weak_eq_strip hκ hp hp' k hA hAb hlam (hg1Q.sub (hg2Q.add hg3Q))
    h1 h2
  have hdir : (fun x => ∑ j, lc j * ux j x) =ᵐ[volume.restrict Q]
      fun x => ∑ j, e j * Uex j x + ∑ j, mc j * Uox j x :=
    hz0.mono fun x hx => sub_eq_zero.1 hx
  have hD := ae_eq_dir_uxx₃ hp.le hQo (isW12pSobolev_mono hu (subset_univ Q))
    (isW12pSobolev_mono hUe (subset_univ Q)) (isW12pSobolev_mono hUo (subset_univ Q))
    lc e mc hdir i
  -- the norm bound
  have hV : obliqueVFun k m uxx i =ᵐ[volume.restrict Q]
      fun x => Uexx k i x + ∑ j, mc j * Uoxx j i x := by
    filter_upwards [hD] with x hx
    have h1' : obliqueVFun k m uxx i x = ∑ j, lc j * uxx j i x := by
      simp only [obliqueVFun, obliqueV, hlc, add_mul, Finset.sum_add_distrib]
      rw [sum_single_mul k (fun j => uxx j i x)]
    rw [h1', hx, sum_single_mul k (fun j => Uexx j i x)]
  set F := eLpNorm f p (volume.restrict Q)
  have hE : eLpNorm (hessNorm Uexx) p (volume.restrict Q) ≤ N * F := by
    refine (le_add_right (le_add_left le_rfl)).trans (hestE.trans (le_of_eq ?_))
    rw [eLpNorm_congr_ae hUeQ]
  have hO : ∀ j, eLpNorm (Uoxx j i) p (volume.restrict Q) ≤ 2 * N * F := fun j => by
    refine (eLpNorm_mono_real (hUo.2.2.2.1 j i |>.restrict Q |> fun h => by
        rw [Measure.restrict_univ] at h; exact h.aestronglyMeasurable)
      fun x => norm_le_hessNorm Uoxx x j i).trans ?_
    exact (eLpNorm_mono_measure _ Measure.restrict_le_self).trans hestO
  have hEk : eLpNorm (Uexx k i) p (volume.restrict Q) ≤ N * F := by
    refine (eLpNorm_mono_real ?_ fun x => norm_le_hessNorm Uexx x k i).trans hE
    have h := (hUe.2.2.2.1 k i).restrict Q
    rw [Measure.restrict_univ] at h
    exact h.aestronglyMeasurable
  have hmO : MemLp (fun x => ∑ j, mc j * Uoxx j i x) p (volume.restrict Q) := by
    have := memLp_finsetSum Finset.univ fun j _ => ((hUo.2.2.2.1 j i).restrict Q).const_mul (mc j)
    rwa [Measure.restrict_univ] at this
  have hmE : MemLp (Uexx k i) p (volume.restrict Q) := by
    have := (hUe.2.2.2.1 k i).restrict Q
    rwa [Measure.restrict_univ] at this
  calc eLpNorm (obliqueVFun k m uxx i) p (volume.restrict Q)
      = eLpNorm (fun x => Uexx k i x + ∑ j, mc j * Uoxx j i x) p (volume.restrict Q) :=
        eLpNorm_congr_ae hV
    _ ≤ eLpNorm (Uexx k i) p (volume.restrict Q) +
          eLpNorm (fun x => ∑ j, mc j * Uoxx j i x) p (volume.restrict Q) :=
        eLpNorm_add_le hp.le
    _ ≤ N * F + ∑ j, ‖mc j‖ₑ * (2 * N * F) := by
        gcongr
        refine (eLpNorm_sum_const_mul_le hp.le Finset.univ mc (fun j => Uoxx j i)).trans ?_
        exact Finset.sum_le_sum fun j _ => by gcongr; exact hO j
    _ ≤ (1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N) * F := by
        rw [← Finset.sum_mul]
        have h2N : N * F ≤ 2 * N * F := by
          gcongr; exact le_mul_of_one_le_left zero_le one_le_two
        calc N * F + (∑ j, ‖mc j‖ₑ) * (2 * N * F)
            ≤ 2 * N * F + (∑ j, ‖mc j‖ₑ) * (2 * N * F) := by gcongr
          _ = (1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N) * F := by simp only [mc]; ring

/-- **Step 2: the bound for `D_i D_ℓ u`** (constant block-diagonal coefficients, `T = −∞`). -/
theorem oblique_step2_bot {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞)
    (k : Fin (d + 1)) (m : Fin (d + 1) → ℝ) (hmk : m k = 0) :
    ∃ N₂ : ℝ≥0∞, N₂ ≠ ∞ ∧ ∀ A : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ,
      IsCh4Coeff κ (fun _ => A) → (∀ j, j ≠ k → A k j = 0) → ∀ lam : ℝ, 0 < lam →
      ∀ u ut ux uxx, IsW12pSobolev p (halfSpace (d + 1) ⊥) u ut ux uxx →
      (fun z => u (linX (obliqueRefl k (Pi.single k 1 + m)) z)) =ᵐ[volume.restrict
        (halfSpace (d + 1) ⊥)] u →
      ∀ i, eLpNorm (obliqueVFun k m uxx i) p (volume.restrict (neumannCyl k ⊥)) ≤
        N₂ * eLpNorm (fun z => modelOp (fun _ => A) uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (neumannCyl k ⊥)) := by
  obtain ⟨N, hN⟩ := oblique_step2_bot_unif hκ hp hp' k
  exact ⟨(1 + ∑ j, ‖(m j : ℂ)‖ₑ) * (2 * N), ENNReal.mul_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.one_ne_top, ENNReal.sum_ne_top.2 fun _ _ => eNorm_ne_top⟩)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top ENNReal.coe_ne_top), hN m hmk⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
