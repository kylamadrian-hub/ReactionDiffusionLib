/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.Thm1_2_6
public import ReactionDiffusionLib.LamLou.Ch01.ParabolicOp
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalW21
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.C21Mul
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger

/-!
# Slice Harnack inequality on `Ω × ℝ` (Lam–Lou, Theorem 4.2.2(1), internal)

For a nonnegative `C^{2,1}` solution `u` on `Ω × ℝ` of `u_t − a^{ij} D_{ij} u − b^i D_i u − c u = 0`
with `D u` continuous up to `∂Ω` and an oblique condition `D u(p) + p⁰ u = 0` on `∂Ω × ℝ`, where the
coefficients are continuous on `Ω̄ × ℝ`, bounded, uniformly elliptic, `p` uniformly oblique,
`0 ≤ p⁰ ≤ Λ p · n`, and `p`, `p⁰` have a modulus `K (|x − y| + |t − s|^γ)`, there is `C` with
`u(x, t) ≤ C u(y, t)` for all `t ∈ ℝ`, `x, y ∈ Ω` (`slice_harnack`).

Proof: the uniform Harnack inequality `lamlou_thm_1_2_6` with `δ₀ = 1`, `T = 2`, applied to
the time translates `u(·, · + t − 2)`; its constant does not depend on the translate. Classical
solutions are strong solutions on every `Q' ⋐ Ω × ℝ` (`isParabolicStrongSolution_of_classical`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Set Filter Topology TauCeti.PDE MeasureTheory
open scoped RealInnerProductSpace

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- A linear form on `ℝ^N` in coordinates. -/
theorem clm_apply_eq_sum (L : E →L[ℝ] ℝ) (v : E) : L v = ∑ i, v i * L (𝐞 i) := by
  conv_lhs => rw [← (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr v]
  simp [map_sum, map_smul]

/-- `parabolicOp` at a point, in coordinates. -/
theorem parabolicOp_apply_eq (A : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (B : E × ℝ → E)
    (C θ : E × ℝ → ℝ) (X : E × ℝ) :
    parabolicOp A B C θ X = deriv (fun s => θ (X.1, s)) X.2 -
      (∑ i, ∑ j, A X i j * fderiv ℝ (fderiv ℝ (fun y => θ (y, X.2))) X.1 (𝐞 i) (𝐞 j) +
        ∑ i, B X i * fderiv ℝ (fun y => θ (y, X.2)) X.1 (𝐞 i) + C X * θ X) := by
  rw [parabolicOp, nonDivergenceOp_apply, clm_apply_eq_sum]

/-- **Classical solutions are strong solutions** on open `Q` with compact closure in `V`
(symmetric principal part). -/
theorem isParabolicStrongSolution_of_classical {V : Set (E × ℝ)}
    {A : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {B : E × ℝ → E} {C u : E × ℝ → ℝ}
    (hu : IsC21On V u) (hsymm : ∀ X ∈ V, ∀ i j, A X i j = A X j i)
    (heq : ∀ X ∈ V, parabolicOp A B C u X = 0) (q : ℝ) {Q : Set (E × ℝ)} (hQ : IsOpen Q)
    (hK : IsCompact (closure Q)) (hQV : closure Q ⊆ V) :
    IsParabolicStrongSolution q Q A B C (fun _ => 0) u := by
  have hV : IsOpen V := hu.1
  have hdiff : ∀ X ∈ V, HasFDerivAt u (fderiv ℝ u X) X := fun X hX =>
    (Ch01Gen.IsC21On.differentiableAt hu hX).hasFDerivAt
  have hcD : ContinuousOn (fderiv ℝ u) V := hu.2.1.continuousOn_fderiv_of_isOpen hV le_rfl
  have hut : ∀ X ∈ V, deriv (fun s => u (X.1, s)) X.2 = fderiv ℝ u X ((0 : E), (1 : ℝ)) :=
    fun X hX => by
      have hl : HasDerivAt (fun s : ℝ => ((X.1, s) : E × ℝ)) ((0 : E), (1 : ℝ)) X.2 :=
        (hasDerivAt_const X.2 X.1).prodMk (hasDerivAt_id X.2)
      have hd : HasFDerivAt u (fderiv ℝ u X) (X.1, X.2) := hdiff X hX
      exact (hd.comp_hasDerivAt X.2 hl).deriv
  have hux : ∀ X ∈ V, ∀ i, fderiv ℝ (fun y => u (y, X.2)) X.1 (𝐞 i) =
      fderiv ℝ u X ((𝐞 i), (0 : ℝ)) := fun X hX i => by
    rw [Ch01Lim.fderiv_slice_eq_comp hu hX]
    rfl
  have hK' : closure Q ⊆ V := hQV
  have hQV' : Q ⊆ V := subset_closure.trans hQV
  refine ⟨fun X => deriv (fun s => u (X.1, s)) X.2,
    fun i X => fderiv ℝ (fun y => u (y, X.2)) X.1 (𝐞 i),
    fun i j X => fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1 (𝐞 j) (𝐞 i), ?_, ?_⟩
  · refine Ch01KS.isW21pSobolev_of_classical hQ hK subset_closure
      (hu.2.1.continuousOn.mono hK') ?_ (fun i => ?_) (fun i l => ?_) (fun X hX => ?_)
      (fun X hX i => ?_) (fun X hX i l => ?_)
    · exact ((hcD.clm_apply continuousOn_const).congr fun X hX => hut X hX).mono hK'
    · exact ((hcD.clm_apply continuousOn_const).congr fun X hX => hux X hX i).mono hK'
    · exact ((hu.2.2.2.clm_apply continuousOn_const).clm_apply continuousOn_const).mono hK'
    · rw [hut X (hQV' hX)]
      exact (hdiff X (hQV' hX)).hasLineDerivAt _
    · rw [hux X (hQV' hX) i]
      exact (hdiff X (hQV' hX)).hasLineDerivAt _
    · set F : E → E →L[ℝ] ℝ := fderiv ℝ (fun y => u (y, X.2)) with hF
      have hFd : HasFDerivAt F (fderiv ℝ F X.1) (X.1 + (0 : ℝ) • (𝐞 l)) := by
        rw [zero_smul, add_zero]
        exact (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hu (hQV' hX)).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ => X.1 + s • (𝐞 l)) (𝐞 l) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const (𝐞 l)).const_add X.1
      have h1 := (ContinuousLinearMap.apply ℝ ℝ (𝐞 i)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        (hFd.comp_hasDerivAt (0 : ℝ) hline)
      unfold HasLineDerivAt
      convert h1 using 1
      · ext s
        simp [F, Function.comp_def]
      · simp
  · refine ae_restrict_of_forall_mem hQ.measurableSet fun X hX => ?_
    have h := heq X (hQV' hX)
    rw [parabolicOp_apply_eq] at h
    have hs : ∑ i, ∑ j, A X i j *
        fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1 (𝐞 j) (𝐞 i) =
        ∑ i, ∑ j, A X i j * fderiv ℝ (fderiv ℝ (fun y => u (y, X.2))) X.1 (𝐞 i) (𝐞 j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [hsymm X (hQV' hX) i j]
    simp only
    rw [hs]
    linarith

/-- `θ_t + L θ` of a time translate, for time-dependent coefficients. -/
theorem parabolicOp_timeShift (A : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (B : E × ℝ → E)
    (C θ : E × ℝ → ℝ) (s : ℝ) (X : E × ℝ) :
    parabolicOp (fun Y => A (Y.1, Y.2 + s)) (fun Y => B (Y.1, Y.2 + s))
        (fun Y => C (Y.1, Y.2 + s)) (fun Y => θ (Y.1, Y.2 + s)) X =
      parabolicOp A B C θ (X.1, X.2 + s) := by
  rw [parabolicOp, parabolicOp, deriv_comp_add_const (fun r => θ (X.1, r)) s X.2]

/-- The time translate of a `C^{2,1}` function on `Ω × ℝ`. -/
theorem isC21On_timeShift {Ω : Set E} {θ : E × ℝ → ℝ} (hθ : IsC21On (Ω ×ˢ univ) θ) (s : ℝ) :
    IsC21On (Ω ×ˢ univ) (fun X => θ (X.1, X.2 + s)) := by
  have h := Ch01Cmp.isC21On_shift hθ s
  have hset : {X : E × ℝ | (X.1, X.2 + s) ∈ Ω ×ˢ (univ : Set ℝ)} = Ω ×ˢ univ := by
    ext X; simp
  rwa [hset] at h

/-- `dist` of time translates. -/
theorem dist_timeShift (X Y : E × ℝ) (s : ℝ) :
    dist X.1 Y.1 + |(X.2 + s) - (Y.2 + s)| = dist X.1 Y.1 + |X.2 - Y.2| := by
  ring_nf

/-- **Slice Harnack inequality on `Ω × ℝ`**, from Theorem 1.2.6. -/
theorem slice_harnack {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {A : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {B p : E × ℝ → E} {C p0 : E × ℝ → ℝ}
    {lam0 Λ κ K γ : ℝ} (hlam0 : 0 < lam0) (hκ : 0 < κ) (hK : 0 ≤ K) (hγ : 0 < γ)
    (hAc : ContinuousOn A (closure Ω ×ˢ univ)) (hBc : ContinuousOn B (closure Ω ×ˢ univ))
    (hCc : ContinuousOn C (closure Ω ×ˢ univ))
    (hell : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ ξ : E,
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A X i j * ξ i * ξ j)
    (hsymm : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ i j, A X i j = A X j i)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (∀ i j, |A X i j| ≤ Λ) ∧ ‖B X‖ ≤ Λ ∧ |C X| ≤ Λ)
    (hobl : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ),
      κ * ‖p X‖ ≤ ⟪p X, -inwardUnitNormal Ω X.1⟫ ∧ κ ≤ ‖p X‖ ∧ 0 ≤ p0 X ∧
        p0 X ≤ Λ * ⟪p X, -inwardUnitNormal Ω X.1⟫)
    (hmod : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), ∀ Y ∈ frontier Ω ×ˢ (univ : Set ℝ),
      ‖p X - p Y‖ ≤ K * (dist X.1 Y.1 + |X.2 - Y.2| ^ γ) ∧
        |p0 X - p0 Y| ≤ K * (dist X.1 Y.1 + |X.2 - Y.2| ^ γ))
    {u : E × ℝ → ℝ} (hu : IsC21On (Ω ×ˢ univ) u) (huc : ContinuousOn u (closure Ω ×ˢ univ))
    {Du : E × ℝ → E →L[ℝ] ℝ} (hDuc : ContinuousOn Du (closure Ω ×ˢ univ))
    (hDu : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1)
    (heq : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), parabolicOp A B C u X = 0)
    (hbc : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), Du X (p X) + p0 X * u X = 0)
    (hpos : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), 0 ≤ u X) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℝ, ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C0 * u (y, t) := by
  set ω : ℝ → ℝ := fun r => K * (r + r ^ γ) with hω
  have hωt : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ω :=
      continuous_const.mul (continuous_id.add (Real.continuous_rpow_const hγ.le))
    have h0 : ω 0 = 0 := by simp [hω, Real.zero_rpow hγ.ne']
    have h1 := hc.tendsto 0
    rw [h0] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  obtain ⟨C0, hC0, hH⟩ := lamlou_thm_1_2_6 (Ω := Ω) 1 one_pos lam0 Λ κ hlam0 hκ ω hωt
  refine ⟨C0, hC0, fun t x hx y hy => ?_⟩
  set s : ℝ := t - 2 with hs
  have hsh : Continuous fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ) := by fun_prop
  have hmapc : ∀ I : Set ℝ, MapsTo (fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ))
      (closure Ω ×ˢ I) (closure Ω ×ˢ univ) := fun I X hX => ⟨hX.1, mem_univ _⟩
  have hmapo : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 2, ((X.1, X.2 + s) : E × ℝ) ∈ Ω ×ˢ (univ : Set ℝ) :=
    fun X hX => ⟨hX.1, mem_univ _⟩
  have hmapf : ∀ X ∈ frontier Ω ×ˢ Icc (0 : ℝ) 2,
      ((X.1, X.2 + s) : E × ℝ) ∈ frontier Ω ×ˢ (univ : Set ℝ) :=
    fun X hX => ⟨hX.1, mem_univ _⟩
  have hset : IsParabolicObliqueSetting Ω 2 (fun Y => A (Y.1, Y.2 + s))
      (fun Y => B (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun Y => p (Y.1, Y.2 + s))
      (fun Y => p0 (Y.1, Y.2 + s)) := by
    refine ⟨⟨hΩ, two_pos, hAc.comp hsh.continuousOn (hmapc _),
      hBc.comp hsh.continuousOn (hmapc _), hCc.comp hsh.continuousOn (hmapc _),
      lam0, hlam0, fun X hX ξ => hell _ (hmapo X hX) ξ⟩, fun X hX => ?_, fun X hX => ?_⟩
    · obtain ⟨h1, h2, -, -⟩ := hobl _ (hmapf X hX)
      have : 0 < κ * ‖p (X.1, X.2 + s)‖ := mul_pos hκ (hκ.trans_le h2)
      exact this.trans_le h1
    · exact (hobl _ (hmapf X hX)).2.2.1
  have hu' : IsC21On (Ω ×ˢ univ) (fun Y : E × ℝ => u (Y.1, Y.2 + s)) := isC21On_timeShift hu s
  have hsymm' : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ i j,
      (fun Y : E × ℝ => A (Y.1, Y.2 + s)) X i j = (fun Y : E × ℝ => A (Y.1, Y.2 + s)) X j i :=
    fun X hX i j => hsymm (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩ i j
  have heq' : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), parabolicOp (fun Y => A (Y.1, Y.2 + s))
      (fun Y => B (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun Y => u (Y.1, Y.2 + s)) X
      = 0 := fun X hX => by
    rw [parabolicOp_timeShift]
    exact heq (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩
  have hstrong : ∀ Q' : Set (E × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 2 →
      IsParabolicStrongSolution ((N : ℝ) + 1) Q' (fun Y => A (Y.1, Y.2 + s))
        (fun Y => B (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun _ => 0)
        (fun Y => u (Y.1, Y.2 + s)) := fun Q' hQ' hK' hsub =>
    isParabolicStrongSolution_of_classical hu' hsymm' heq' _ hQ' hK'
      (hsub.trans (prod_mono subset_rfl (subset_univ _)))
  have hDu' : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 2,
      HasFDerivAt (fun y => u (y, X.2 + s)) (Du (X.1, X.2 + s)) X.1 :=
    fun X hX => hDu (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩
  have hDuc' : ContinuousOn (fun X : E × ℝ => Du (X.1, X.2 + s)) (closure Ω ×ˢ Icc 0 2) :=
    hDuc.comp hsh.continuousOn (hmapc _)
  have huc' : ContinuousOn (fun X : E × ℝ => u (X.1, X.2 + s)) (closure Ω ×ˢ Icc 0 2) :=
    huc.comp hsh.continuousOn (hmapc _)
  have h := hH 2 one_le_two (fun Y => A (Y.1, Y.2 + s)) (fun Y => B (Y.1, Y.2 + s))
    (fun Y => p (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun Y => p0 (Y.1, Y.2 + s)) hset
    (fun X hX ξ => hell _ (hmapo X hX) ξ) (fun X hX => hbd _ (hmapo X hX))
    (fun X hX => by
      obtain ⟨h1, h2, -, h4⟩ := hobl _ (hmapf X hX)
      exact ⟨h1, h2, h4⟩)
    (fun X hX Y hY => by
      obtain ⟨h1, h2⟩ := hmod _ (hmapf X hX) _ (hmapf Y hY)
      have hd1 : dist X.1 Y.1 ≤ dist X Y := by rw [Prod.dist_eq]; exact le_max_left _ _
      have hd2 : |X.2 - Y.2| ≤ dist X Y := by
        rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
      have hr : |X.2 - Y.2| ^ γ ≤ dist X Y ^ γ :=
        Real.rpow_le_rpow (abs_nonneg _) hd2 hγ.le
      have hle : K * (dist X.1 Y.1 + |(X.2 + s) - (Y.2 + s)| ^ γ) ≤ ω (dist X Y) := by
        rw [show (X.2 + s) - (Y.2 + s) = X.2 - Y.2 by ring, hω]
        exact mul_le_mul_of_nonneg_left (add_le_add hd1 hr) hK
      exact ⟨h1.trans hle, h2.trans hle⟩)
    (fun Y => u (Y.1, Y.2 + s)) huc' hstrong (fun X hX => hpos _ (hmapo X hX))
    ⟨huc', _, hDuc', hDu', fun X hX => (hbc (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩).le⟩
    ⟨huc', _, hDuc', hDu', fun X hX => (hbc (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩).ge⟩
    2 ⟨one_le_two, le_rfl⟩ x hx y hy
  have ht : (2 : ℝ) + s = t := by rw [hs]; ring
  simpa only [ht] using h

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
