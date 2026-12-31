/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysOp
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpTransform
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data

/-!
# Lower bound of a component by a decoupled scalar solution (internal)

Let `u ≥ 0` solve the cooperative system on `[0, T]` (`IsSysSol`, `|c_{kℓ}| ≤ M`,
`c_{kℓ} ≥ 0` for `k ≠ ℓ`) and let `h ≥ 0` solve the scalar homogeneous problem of component
`k` (zero-order coefficient `0`) with `h(·, 0) ≤ u_k(·, 0)`. Then `e^{−M t} h ≤ u_k`
(`IsSysSol.exp_mul_le`): `v = e^{−M t} h − u_k` satisfies
`v_t − a_k^{ij} D_{ij} v − b_k^i D_i v − c_{kk} v = −(M + c_{kk}) e^{−M t} h −
∑_{ℓ ≠ k} c_{kℓ} u_ℓ ≤ 0`, `B_k v = 0`, `v(·, 0) ≤ 0`, so `v ≤ 0` (`wmp_source`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.IsSysSol.exp_mul_le`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch01Huska

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  {C : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin K) (Fin K) ℝ} {T lam Λ M : ℝ}

/-- **Lower bound by a decoupled scalar solution.** See the module docstring. -/
theorem IsSysSol.exp_mul_le (H : SysBase Ω lam Λ M T a b p p0 C)
    {u : Fin K → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSysSol Ω a b p p0 C 0 T u)
    (hu0 : ∀ l, ∀ x ∈ closure Ω, 0 ≤ u l (x, 0)) (k : Fin K)
    {h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hh : IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (fun _ => 0) h)
    (hh0 : ∀ x ∈ closure Ω, h (x, 0) ≤ u k (x, 0))
    (hhnn : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ h X) :
    ∀ x ∈ closure Ω, ∀ t ∈ Icc 0 T, Real.exp (-M * t) * h (x, t) ≤ u k (x, t) := by
  have hpos := hu.nonneg H.hH H.hM H.hCb' H.hcoop hu0
  have hHk := H.hH k
  obtain ⟨Dh, hDhc, hDhd, hBh⟩ := hh.grad
  obtain ⟨Du, hDuc, hDud, hBu⟩ := (hu k).grad
  set v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => Real.exp (-M * X.2) * h X - u k X
    with hv
  have hvc : ContinuousOn v (closure Ω ×ˢ Icc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.mul
      hh.cont).sub (hu k).cont
  have hsub : ∀ Q' : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 T →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q' (a k) (b k) (fun X => C X k k)
        (fun X => -(M + C X k k) * (Real.exp (-M * X.2) * h X) -
          ∑ l ∈ Finset.univ.erase k, C X k l * u l X) v := by
    intro Q' h1 h2 h3
    have hQT : Q' ⊆ univ ×ˢ Icc 0 T := fun X hX =>
      ⟨mem_univ _, Ioo_subset_Icc_self (h3 (subset_closure hX)).2⟩
    obtain ⟨ht, hx, hxx, hW, heq⟩ := hh.strong Q' h1 h2 h3
    obtain ⟨ut, ux, uxx, hW', heq'⟩ := (hu k).strong Q' h1 h2 h3
    have hE := Ch01KS.isW21pSobolev_exp_mul hQT M hW
    refine ⟨fun X => 1 * (Real.exp (-M * X.2) * (ht X - M * h X)) - ut X,
      fun i X => 1 * (Real.exp (-M * X.2) * hx i X) - ux i X,
      fun i j X => 1 * (Real.exp (-M * X.2) * hxx i j X) - uxx i j X, ?_, ?_⟩
    · have := Ch01KS.isW21pSobolev_comb 1 hE hW'
      simpa only [hv, one_mul] using this
    · filter_upwards [heq, heq'] with X hX hX'
      have hsplit : ∑ l, C X k l * u l X =
          C X k k * u k X + ∑ l ∈ Finset.univ.erase k, C X k l * u l X :=
        (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
      have e1 : ∑ i, ∑ j, a k X i j * (1 * (Real.exp (-M * X.2) * hxx i j X) - uxx i j X) =
          Real.exp (-M * X.2) * ∑ i, ∑ j, a k X i j * hxx i j X -
            ∑ i, ∑ j, a k X i j * uxx i j X := by
        simp only [one_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have e2 : ∑ i, (b k X).ofLp i * (1 * (Real.exp (-M * X.2) * hx i X) - ux i X) =
          Real.exp (-M * X.2) * ∑ i, (b k X).ofLp i * hx i X - ∑ i, (b k X).ofLp i * ux i X := by
        simp only [one_mul, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun i _ => by ring
      simp only [zero_mul, sub_zero] at hX hX'
      rw [e1, e2]
      simp only [hv]
      rw [hsplit] at hX'
      have : Real.exp (-M * X.2) * (ht X - ∑ i, ∑ j, a k X i j * hxx i j X -
          ∑ i, (b k X).ofLp i * hx i X) = 0 := by rw [hX, mul_zero]
      nlinarith
  have hDc : ContinuousOn (fun X => Real.exp (-M * X.2) • Dh X - Du X) (closure Ω ×ˢ Ioc 0 T) :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).continuousOn.smul
      hDhc).sub hDuc
  have hDd : ∀ X ∈ Ω ×ˢ Ioc 0 T,
      HasFDerivAt (fun y => v (y, X.2)) (Real.exp (-M * X.2) • Dh X - Du X) X.1 :=
    fun X hX => ((hDhd X hX).const_smul (Real.exp (-M * X.2))).sub (hDud X hX)
  have hBc : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      (Real.exp (-M * X.2) • Dh X - Du X) (p k X) + p0 k X * v X ≤ 0 := by
    intro X hX
    have h1 := hBh X hX
    have h2 := hBu X hX
    simp only [sub_apply, smul_apply, smul_eq_mul, hv]
    have : Real.exp (-M * X.2) * (Dh X) (p k X) - (Du X) (p k X) +
        p0 k X * (Real.exp (-M * X.2) * h X - u k X) =
        Real.exp (-M * X.2) * ((Dh X) (p k X) + p0 k X * h X) -
          ((Du X) (p k X) + p0 k X * u k X) := by ring
    rw [this, h1, h2]; simp
  have hco : CoeffBdOn (Ω ×ˢ Ioo 0 T) lam (Λ + M) (a k) (b k) (fun X => C X k k) := by
    refine ⟨fun X hX => hHk.hco.hell X ⟨hX.1, mem_univ _⟩, fun X hX => ?_,
      fun i j => hHk.hco.ham i j |>.mono_measure (Measure.restrict_mono (prod_mono subset_rfl
        (subset_univ _)) le_rfl), fun i => hHk.hco.hbm i |>.mono_measure
        (Measure.restrict_mono (prod_mono subset_rfl (subset_univ _)) le_rfl)⟩
    obtain ⟨h1, h2, h3⟩ := hHk.hco.hbd X ⟨hX.1, mem_univ _⟩
    have h4 := H.hCb' X hX k k
    have hM0 := H.hM
    simp only [abs_zero] at h3
    exact ⟨fun i j => (h1 i j).trans (by linarith), h2.trans (by linarith), h4.trans (by linarith)⟩
  have hw := wmp_source (k := M) (F := 0) (M := 0) hHk.hN hHk.hΩ hHk.hlam hco H.hM
    (fun X hX => (le_abs_self _).trans (H.hCb' X hX k k)) hvc hsub le_rfl ?_ hDc hDd hBc
    (fun X hX => hHk.hobl X ⟨hX.1, mem_univ _⟩) le_rfl (fun x hx => by
      have := hh0 x hx
      simp only [hv, mul_zero, Real.exp_zero, one_mul]
      linarith)
  · intro x hx t ht
    have := hw x hx t ht
    simp only [hv, zero_mul, add_zero, mul_zero] at this
    linarith
  · refine (ae_restrict_mem (hHk.hΩ.isOpen.measurableSet.prod measurableSet_Ioo)).mono
      fun X hX => ?_
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have hhX := hhnn X hXc
    have hM' : 0 ≤ M + C X k k := by
      have := H.hCb' X hX k k
      linarith [neg_abs_le (C X k k)]
    have hs : 0 ≤ ∑ l ∈ Finset.univ.erase k, C X k l * u l X :=
      Finset.sum_nonneg fun l hl => mul_nonneg (H.hcoop k l (Finset.ne_of_mem_erase hl).symm X hX)
        (hpos l X.1 hXc.1 X.2 hXc.2)
    have : 0 ≤ (M + C X k k) * (Real.exp (-M * X.2) * h X) :=
      mul_nonneg hM' (mul_nonneg (Real.exp_pos _).le hhX)
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
