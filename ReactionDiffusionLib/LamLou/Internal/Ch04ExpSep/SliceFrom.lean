/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Coeff
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger

/-!
# Uniform slice Harnack inequality on half-cylinders (Lam–Lou, Theorem 4.2.2(3), internal)

`slice_harnack_from`: the uniform Harnack inequality `lamlou_thm_1_2_6` (`δ₀ = 1`, `T = 2`)
for nonnegative `C^{2,1}` solutions on `Ω × (s₀, ∞)`, with **one** constant for all `s₀` and all
solutions: `u(x, t) ≤ C u(y, t)` for `t > s₀ + 2`. Same proof as
`Ch04Harnack.slice_harnack` (time translates `u(·, · + t − 2)`), with the quantifiers reordered.
`slice_harnack_from'`: the constants `κ`, `Λ`, `K` computed from bounds (as `slice_harnack'`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open Set Filter Topology TauCeti.PDE MeasureTheory
open ReactionDiffusionLib.LamLou.Internal.Ch04Harnack
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Uniform slice Harnack inequality on half-cylinders**, from Theorem 1.2.6. -/
theorem slice_harnack_from {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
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
        |p0 X - p0 Y| ≤ K * (dist X.1 Y.1 + |X.2 - Y.2| ^ γ)) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ s₀ : ℝ, ∀ u : E × ℝ → ℝ, ∀ Du : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) u → ContinuousOn u (closure Ω ×ˢ Ioi s₀) →
      ContinuousOn Du (closure Ω ×ˢ Ioi s₀) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, parabolicOp A B C u X = 0) →
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀, Du X (p X) + p0 X * u X = 0) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, 0 ≤ u X) →
      ∀ t : ℝ, s₀ + 2 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C0 * u (y, t) := by
  set ω : ℝ → ℝ := fun r => K * (r + r ^ γ) with hω
  have hωt : Tendsto ω (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous ω :=
      continuous_const.mul (continuous_id.add (Real.continuous_rpow_const hγ.le))
    have h0 : ω 0 = 0 := by simp [hω, Real.zero_rpow hγ.ne']
    have h1 := hc.tendsto 0
    rw [h0] at h1
    exact tendsto_nhdsWithin_of_tendsto_nhds h1
  obtain ⟨C0, hC0, hH⟩ := lamlou_thm_1_2_6 (Ω := Ω) 1 one_pos lam0 Λ κ hlam0 hκ ω hωt
  refine ⟨C0, hC0, fun s₀ u Du hu huc hDuc hDu heq hbc hpos t ht x hx y hy => ?_⟩
  set s : ℝ := t - 2 with hs
  have hss : s₀ < s := by rw [hs]; linarith
  have hsh : Continuous fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ) := by fun_prop
  have hmapc : MapsTo (fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ))
      (closure Ω ×ˢ Icc 0 2) (closure Ω ×ˢ Ioi s₀) := fun X hX =>
    ⟨hX.1, show s₀ < X.2 + s by linarith [hX.2.1]⟩
  have hmapu : ∀ I : Set ℝ, MapsTo (fun X : E × ℝ => ((X.1, X.2 + s) : E × ℝ))
      (closure Ω ×ˢ I) (closure Ω ×ˢ univ) := fun I X hX => ⟨hX.1, mem_univ _⟩
  have hmapo : ∀ X ∈ Ω ×ˢ Ioc (0 : ℝ) 2, ((X.1, X.2 + s) : E × ℝ) ∈ Ω ×ˢ (univ : Set ℝ) :=
    fun X hX => ⟨hX.1, mem_univ _⟩
  have hmapo' : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 2, ((X.1, X.2 + s) : E × ℝ) ∈ Ω ×ˢ Ioi s₀ :=
    fun X hX => ⟨hX.1, show s₀ < X.2 + s by linarith [hX.2.1]⟩
  have hmapf : ∀ X ∈ frontier Ω ×ˢ Icc (0 : ℝ) 2,
      ((X.1, X.2 + s) : E × ℝ) ∈ frontier Ω ×ˢ (univ : Set ℝ) :=
    fun X hX => ⟨hX.1, mem_univ _⟩
  have hmapf' : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 2,
      ((X.1, X.2 + s) : E × ℝ) ∈ frontier Ω ×ˢ Ioi s₀ :=
    fun X hX => ⟨hX.1, show s₀ < X.2 + s by linarith [hX.2.1]⟩
  have hset : IsParabolicObliqueSetting Ω 2 (fun Y => A (Y.1, Y.2 + s))
      (fun Y => B (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun Y => p (Y.1, Y.2 + s))
      (fun Y => p0 (Y.1, Y.2 + s)) := by
    refine ⟨⟨hΩ, two_pos, hAc.comp hsh.continuousOn (hmapu _),
      hBc.comp hsh.continuousOn (hmapu _), hCc.comp hsh.continuousOn (hmapu _),
      lam0, hlam0, fun X hX ξ => hell _ (hmapo X hX) ξ⟩, fun X hX => ?_, fun X hX => ?_⟩
    · obtain ⟨h1, h2, -, -⟩ := hobl _ (hmapf X hX)
      have : 0 < κ * ‖p (X.1, X.2 + s)‖ := mul_pos hκ (hκ.trans_le h2)
      exact this.trans_le h1
    · exact (hobl _ (hmapf X hX)).2.2.1
  set V : Set (E × ℝ) := {X : E × ℝ | (X.1, X.2 + s) ∈ Ω ×ˢ Ioi s₀} with hV
  have hu' : IsC21On V (fun Y : E × ℝ => u (Y.1, Y.2 + s)) := Ch01Cmp.isC21On_shift hu s
  have hsymm' : ∀ X ∈ V, ∀ i j,
      (fun Y : E × ℝ => A (Y.1, Y.2 + s)) X i j = (fun Y : E × ℝ => A (Y.1, Y.2 + s)) X j i :=
    fun X hX i j => hsymm (X.1, X.2 + s) ⟨hX.1, mem_univ _⟩ i j
  have heq' : ∀ X ∈ V, parabolicOp (fun Y => A (Y.1, Y.2 + s))
      (fun Y => B (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun Y => u (Y.1, Y.2 + s)) X
      = 0 := fun X hX => by
    rw [parabolicOp_timeShift]
    exact heq (X.1, X.2 + s) hX
  have hstrong : ∀ Q' : Set (E × ℝ), IsOpen Q' → IsCompact (closure Q') →
      closure Q' ⊆ Ω ×ˢ Ioo 0 2 →
      IsParabolicStrongSolution ((N : ℝ) + 1) Q' (fun Y => A (Y.1, Y.2 + s))
        (fun Y => B (Y.1, Y.2 + s)) (fun Y => C (Y.1, Y.2 + s)) (fun _ => 0)
        (fun Y => u (Y.1, Y.2 + s)) := fun Q' hQ' hK' hsub =>
    isParabolicStrongSolution_of_classical hu' hsymm' heq' _ hQ' hK'
      (hsub.trans fun X hX => show (X.1, X.2 + s) ∈ Ω ×ˢ Ioi s₀ from
        ⟨hX.1, show s₀ < X.2 + s by linarith [hX.2.1]⟩)
  have hDu' : ∀ X ∈ Ω ×ˢ Icc (0 : ℝ) 2,
      HasFDerivAt (fun y => u (y, X.2 + s)) (Du (X.1, X.2 + s)) X.1 :=
    fun X hX => hDu (X.1, X.2 + s) (hmapo' X hX)
  have hDuc' : ContinuousOn (fun X : E × ℝ => Du (X.1, X.2 + s)) (closure Ω ×ˢ Icc 0 2) :=
    hDuc.comp hsh.continuousOn hmapc
  have huc' : ContinuousOn (fun X : E × ℝ => u (X.1, X.2 + s)) (closure Ω ×ˢ Icc 0 2) :=
    huc.comp hsh.continuousOn hmapc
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
    (fun Y => u (Y.1, Y.2 + s)) huc' hstrong
    (fun X hX => hpos _ (hmapo' X ⟨hX.1, hX.2.1.le, hX.2.2⟩))
    ⟨huc', _, hDuc', hDu', fun X hX => (hbc (X.1, X.2 + s) (hmapf' X hX)).le⟩
    ⟨huc', _, hDuc', hDu', fun X hX => (hbc (X.1, X.2 + s) (hmapf' X hX)).ge⟩
    2 ⟨one_le_two, le_rfl⟩ x hx y hy
  have ht' : (2 : ℝ) + s = t := by rw [hs]; ring
  simpa only [ht'] using h

/-- `slice_harnack_from` with the constants `κ`, `Λ`, `K` computed from bounds. -/
theorem slice_harnack_from' {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {A : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {B p : E × ℝ → E} {C p0 : E × ℝ → ℝ}
    {lam0 m γ : ℝ} (hlam0 : 0 < lam0) (hm : 0 < m) (hγ : 0 < γ)
    (hAc : ContinuousOn A (closure Ω ×ˢ univ)) (hBc : ContinuousOn B (closure Ω ×ˢ univ))
    (hCc : ContinuousOn C (closure Ω ×ˢ univ))
    (hell : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ ξ : E,
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, A X i j * ξ i * ξ j)
    (hsymm : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), ∀ i j, A X i j = A X j i)
    (hAb : ∀ i j, IsBddOn (Ω ×ˢ univ) (fun X => A X i j)) (hBb : IsBddOn (Ω ×ˢ univ) B)
    (hCb : IsBddOn (Ω ×ˢ univ) C)
    (hpn : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), m ≤ ⟪p X, -inwardUnitNormal Ω X.1⟫)
    (hp0 : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), 0 ≤ p0 X)
    (hpb : IsBddOn (frontier Ω ×ˢ univ) p) (hp0b : IsBddOn (frontier Ω ×ˢ univ) p0)
    (hpm : HasModOn γ (frontier Ω ×ˢ univ) p) (hp0m : HasModOn γ (frontier Ω ×ˢ univ) p0) :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ s₀ : ℝ, ∀ u : E × ℝ → ℝ, ∀ Du : E × ℝ → E →L[ℝ] ℝ,
      IsC21On (Ω ×ˢ Ioi s₀) u → ContinuousOn u (closure Ω ×ˢ Ioi s₀) →
      ContinuousOn Du (closure Ω ×ˢ Ioi s₀) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, HasFDerivAt (fun y => u (y, X.2)) (Du X) X.1) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, parabolicOp A B C u X = 0) →
      (∀ X ∈ frontier Ω ×ˢ Ioi s₀, Du X (p X) + p0 X * u X = 0) →
      (∀ X ∈ Ω ×ˢ Ioi s₀, 0 ≤ u X) →
      ∀ t : ℝ, s₀ + 2 < t → ∀ x ∈ Ω, ∀ y ∈ Ω, u (x, t) ≤ C0 * u (y, t) := by
  obtain ⟨Ma, hMa0, hMa⟩ := exists_bound_fintype (ι := Fin N × Fin N)
    (f := fun ij X => A X ij.1 ij.2) fun ij => hAb ij.1 ij.2
  obtain ⟨MB, hMB⟩ := hBb
  obtain ⟨MC, hMC⟩ := hCb
  obtain ⟨Mp, hMp⟩ := hpb
  obtain ⟨Mp0, hMp0⟩ := hp0b
  obtain ⟨K1, hK1, hK1'⟩ := hpm
  obtain ⟨K2, hK2, hK2'⟩ := hp0m
  set Mp' : ℝ := max Mp m with hMp'
  have hMp'pos : 0 < Mp' := hm.trans_le (le_max_right _ _)
  set κ : ℝ := min (m / Mp') m with hκ
  have hκpos : 0 < κ := lt_min (div_pos hm hMp'pos) hm
  set Λ : ℝ := Ma + |MB| + |MC| + |Mp0| / m with hΛ
  have hpnorm : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), m ≤ ‖p X‖ := fun X hX => by
    refine (hpn X hX).trans ((real_inner_le_norm _ _).trans ?_)
    rw [norm_neg, norm_inwardUnitNormal_eq_one hΩ hX.1, mul_one]
  refine slice_harnack_from hΩ (Λ := Λ) (κ := κ) (K := K1 + K2) (γ := γ) hlam0 hκpos
    (add_nonneg hK1 hK2) hγ hAc hBc hCc hell hsymm (fun X hX => ⟨fun i j => ?_, ?_, ?_⟩)
    (fun X hX => ⟨?_, ?_, hp0 X hX, ?_⟩) (fun X hX Y hY => ⟨?_, ?_⟩)
  · have := hMa (i, j) X hX
    rw [Real.norm_eq_abs] at this
    have : 0 ≤ |MB| + |MC| + |Mp0| / m := by positivity
    linarith
  · have := hMB X hX
    have : 0 ≤ |MC| + |Mp0| / m := by positivity
    linarith [le_abs_self MB]
  · have := hMC X hX
    rw [Real.norm_eq_abs] at this
    have : 0 ≤ |MB| + |Mp0| / m := by positivity
    linarith [le_abs_self MC]
  · have h1 : ‖p X‖ ≤ Mp' := (hMp X hX).trans (le_max_left _ _)
    calc κ * ‖p X‖ ≤ m / Mp' * Mp' :=
          mul_le_mul (min_le_left _ _) h1 (norm_nonneg _) (div_pos hm hMp'pos).le
      _ = m := div_mul_cancel₀ m hMp'pos.ne'
      _ ≤ _ := hpn X hX
  · exact (min_le_right _ _).trans (hpnorm X hX)
  · have h1 : p0 X ≤ |Mp0| := (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hMp0 X hX).trans
      (le_abs_self _))
    have h2 : |Mp0| = |Mp0| / m * m := (div_mul_cancel₀ _ hm.ne').symm
    have h3 : |Mp0| / m ≤ Λ := by
      have : 0 ≤ Ma + |MB| + |MC| := by positivity
      linarith
    have h4 := hpn X hX
    have h5 : 0 ≤ |Mp0| / m := by positivity
    calc p0 X ≤ |Mp0| / m * m := h2 ▸ h1
      _ ≤ |Mp0| / m * ⟪p X, -inwardUnitNormal Ω X.1⟫ := mul_le_mul_of_nonneg_left h4 h5
      _ ≤ Λ * ⟪p X, -inwardUnitNormal Ω X.1⟫ :=
          mul_le_mul_of_nonneg_right h3 (hm.le.trans h4)
  · have hd : 0 ≤ dist X.1 Y.1 + |X.2 - Y.2| ^ γ :=
      add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    refine (hK1' X hX Y hY).trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_right (mul_nonneg hK2 hd)
  · have hd : 0 ≤ dist X.1 Y.1 + |X.2 - Y.2| ^ γ :=
      add_nonneg dist_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
    have := hK2' X hX Y hY
    rw [Real.norm_eq_abs] at this
    refine this.trans ?_
    rw [add_mul]
    exact le_add_of_nonneg_left (mul_nonneg hK1 hd)

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
