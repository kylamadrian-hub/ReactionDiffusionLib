/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Basic
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135

/-!
# A maximum principle for `C¹(Ω̄) ∩ W^{2,N+2}_loc(Ω)` functions with an oblique condition

Lam–Lou, p. 16: "Given `f ∈ C(Ω̄)`, it is well-known that (1.25) has a unique solution". To
identify a classical solution of `L w = g`, `B w = 0` (`w ∈ C²(Ω) ∩ C¹(Ω̄)`) with the strong
solution, the difference `z` of the two is only known to be `C¹` up to the boundary and of class
`W^{2,N+2}` on balls inside `Ω`. For such `z`, with `c` replaced by `c − λ` for `λ` large:
if `(L + λ) z ≤ 0` a.e. in `Ω` (Gilbarg–Trudinger sign: `aⁱʲDᵢⱼz + bⁱDᵢz + (c − λ)z ≥ 0`) and
`B z ≤ 0` on `∂Ω`, then `z ≤ 0` on `Ω̄`.

Proof: let `h` be the boundary weight of `Comparison.exists_boundary_weight` (`h ≤ 0` on `Ω̄`,
`B h < 0` on `∂Ω`) and `h' = h − 1`. If `z > 0` somewhere, then `φ = z + εh'` has a positive
maximum `m` on `Ω̄` for small `ε > 0`:
* at an interior maximum point, `m − φ ≥ 0` vanishes there and `(L + λ)(m − φ) > 0` a.e. on a
  ball, which the weak Harnack inequality excludes (`Comparison.false_of_strongOp_neg`);
* at a boundary maximum point, the oblique derivative of `φ` along `p` is `≥ 0`
  (`Comparison.sum_mul_nonneg_of_isMaxOn`), while `B φ ≤ ε B h' < 0`.

## Main statements

* `exists_nonpos_of_strongOp_nonneg`
* `exists_eqOn_zero_of_strongOp_eq_zero`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open MeasureTheory Set Metric Filter TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- The classical derivatives of `h − 1` are those of `h`. -/
theorem classD_sub_one (h : EuclideanSpace ℝ (Fin N) → ℝ) (i : Fin N)
    (x : EuclideanSpace ℝ (Fin N)) :
    Comparison.classD (fun y => h y - 1) i x = Comparison.classD h i x := by
  simp only [Comparison.classD, fderiv_sub_const]

/-- **Maximum principle for `C¹(Ω̄) ∩ W^{2,N+2}_loc(Ω)` functions, oblique condition.** In the
setting of Lam–Lou, Chapter 1, there is `λ₁` such that for `λ ≥ λ₁`: if `z` is continuous on
`Ω̄`, differentiable in `Ω` with derivative `∑ᵢ Dzᵢ eᵢ*` where the `Dzᵢ` are continuous on `Ω̄`,
of class `W^{2,N+2}` (weak derivatives `Dz`, `D2z`) on a ball around every point of `Ω`,
`aⁱʲDᵢⱼz + bⁱDᵢz + (c − λ)z ≥ 0` a.e. in `Ω`, and `pⁱDᵢz + p₀z ≤ 0` on `∂Ω`, then `z ≤ 0` on
`Ω̄`. -/
theorem exists_nonpos_of_strongOp_nonneg (hset : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ lam1 : ℝ, ∀ lam : ℝ, lam1 ≤ lam →
      ∀ (z : EuclideanSpace ℝ (Fin N) → ℝ) (Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
        (D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
        ContinuousOn z (closure Ω) → (∀ i, ContinuousOn (Dz i) (closure Ω)) →
        (∀ x ∈ Ω, HasFDerivAt z (∑ i, Dz i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) →
        (∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧
          HasW2pWeakDerivs (ball x r) ((N + 2 : ℕ) : ℝ≥0∞) z Dz D2z) →
        (∀ᵐ x ∂(volume.restrict Ω), 0 ≤ strongOp a b (fun y => c y - lam) z Dz D2z x) →
        (∀ x ∈ frontier Ω, ∑ i, p x i * Dz i x + p0 x * z x ≤ 0) →
        ∀ x ∈ closure Ω, z x ≤ 0 := by
  have hΩo := PrincipalEigen.setting_isOpen hset
  have hΩb := PrincipalEigen.setting_isBounded hset
  have hΩs := PrincipalEigen.setting_isSmoothBoundedDomain hset
  obtain ⟨h, hh, hh0, hhB⟩ :=
    Comparison.exists_boundary_weight hset.1 hset.2.2.2.2.2.1 hset.2.2.2.2.2.2
  obtain ⟨K, hK0, hK⟩ := PrincipalEigen.setting_exists_coeff_bound hset
  obtain ⟨lam0, hlam0, hell⟩ := hset.2.2.2.2.1
  set h' : EuclideanSpace ℝ (Fin N) → ℝ := fun x => h x - 1 with hh'def
  have hh' : ContDiff ℝ 2 h' := hh.sub contDiff_const
  obtain ⟨M, hM⟩ := Comparison.exists_abs_nonDivergenceOp_le hΩb
    (fun x hx => hK x (subset_closure hx)) hh'
  have hM0 : 0 ≤ M := by
    obtain ⟨x, hx⟩ := (PrincipalEigen.setting_isConnected hset).nonempty
    exact (abs_nonneg _).trans (hM x hx)
  refine ⟨K + M + 1, fun lam hlam z Dz D2z hzc hDzc hzd hzW hzL hzB => ?_⟩
  have hlam_pos : 0 < lam := by linarith
  by_contra hneg
  push Not at hneg
  obtain ⟨x₁, hx₁, hzx₁⟩ := hneg
  set ε : ℝ := z x₁ / (2 * (|h' x₁| + 1)) with hεdef
  have hε : 0 < ε := by positivity
  have hεx₁ : 0 < 1 * z x₁ + ε * h' x₁ := by
    have h1 : ε * |h' x₁| ≤ z x₁ / 2 := by
      rw [hεdef, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg (h' x₁)]
    have h2 : -(ε * |h' x₁|) ≤ ε * h' x₁ := by
      rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_abs_le _) hε.le
    linarith
  set φ : EuclideanSpace ℝ (Fin N) → ℝ := fun x => 1 * z x + ε * h' x with hφdef
  have hh'c : Continuous h' := hh'.continuous
  have hφc : ContinuousOn φ (closure Ω) :=
    (continuousOn_const.mul hzc).add (continuousOn_const.mul hh'c.continuousOn)
  obtain ⟨x₀, hx₀, hmax⟩ := hΩb.isCompact_closure.exists_isMaxOn ⟨x₁, hx₁⟩ hφc
  set m := φ x₀ with hmdef
  have hm : 0 < m := lt_of_lt_of_le hεx₁ (hmax hx₁)
  have hD1 : ContDiff ℝ 1 (fderiv ℝ h') := hh'.fderiv_right (by norm_num)
  have hDh'c : ∀ i, Continuous (Comparison.classD h' i) := fun i =>
    (hD1.continuous.clm_apply continuous_const)
  by_cases hx₀Ω : x₀ ∈ Ω
  · -- interior maximum: weak Harnack
    obtain ⟨r, hr, hrΩ, hW⟩ := hzW x₀ hx₀Ω
    have hWh : HasW2pWeakDerivs (ball x₀ r) ((N + 2 : ℕ) : ℝ≥0∞) h'
        (Comparison.classD h') (Comparison.classD2 h') :=
      Comparison.hasW2pWeakDerivs_of_contDiff isBounded_ball (by exact_mod_cast (by omega)) hh'
    have hWφ := Comparison.hasW2pWeakDerivs_lin hW hWh 1 ε
    have hW1 : HasW2pWeakDerivs (ball x₀ r) ((N + 2 : ℕ) : ℝ≥0∞) (fun _ => (1 : ℝ))
        (fun _ _ => 0) (fun _ _ _ => 0) :=
      StrongMax.hasW2pWeakDerivs_one isBounded_ball (by exact_mod_cast (by omega))
    have hWψ := Comparison.hasW2pWeakDerivs_lin hW1 hWφ m (-1)
    refine Comparison.false_of_strongOp_neg (b := b) (c := fun y => c y - lam) (K := K + lam)
      hlam0 hr (fun x hx ξ => hell x (hrΩ hx) ξ) (fun x hx => ?_) hWψ ?_ ?_ ?_ ?_
    · obtain ⟨h1, h2, h3⟩ := hK x (subset_closure (hrΩ hx))
      refine ⟨fun i j => (h1 i j).trans (by linarith), h2.trans (by linarith), ?_⟩
      calc |c x - lam| ≤ |c x| + |lam| := abs_sub _ _
        _ ≤ K + lam := by rw [abs_of_pos hlam_pos]; linarith
    · exact (continuousOn_const.mul continuousOn_const).add
        (continuousOn_const.mul (hφc.mono (hrΩ.trans subset_closure)))
    · intro x hx
      have h1 : φ x ≤ m := hmax (subset_closure (hrΩ hx))
      have h2 : φ x = 1 * z x + ε * h' x := rfl
      simp only [mul_one, neg_one_mul]
      linarith
    · simp only [mul_one, neg_one_mul]
      exact add_neg_cancel m
    · have hL' := ae_restrict_of_ae_restrict_of_subset hrΩ hzL
      filter_upwards [hL', ae_restrict_mem measurableSet_ball] with x hx hxb
      have hxΩ := hrΩ hxb
      rw [Comparison.strongOp_lin, Comparison.strongOp_lin, PrincipalEigen.strongOp_sub_const,
        PrincipalEigen.strongOp_sub_const, Comparison.strongOp_classD]
      have hcx : c x - lam < 0 := by
        have := (hK x (subset_closure hxΩ)).2.2
        linarith [le_abs_self (c x)]
      have hND : -M ≤ nonDivergenceOp a b c h' x := by
        have := hM x hxΩ
        linarith [neg_abs_le (nonDivergenceOp a b c h' x)]
      have hh'x : h' x ≤ -1 := by
        have := hh0 x (subset_closure hxΩ)
        simp only [hh'def]; linarith
      have h1 : strongOp a b c (fun _ => (1 : ℝ)) (fun _ _ => 0) (fun _ _ _ => 0) x -
          lam * 1 = c x - lam := by
        simp [strongOp]
      rw [h1]
      have hzx : 0 ≤ strongOp a b c z Dz D2z x - lam * z x := by
        rwa [PrincipalEigen.strongOp_sub_const] at hx
      have h2 : 0 ≤ nonDivergenceOp a b c h' x - lam * h' x := by nlinarith
      have h3 : m * (c x - lam) < 0 := mul_neg_of_pos_of_neg hm hcx
      have h4 : 0 ≤ ε * (nonDivergenceOp a b c h' x - lam * h' x) := mul_nonneg hε.le h2
      have h5 : nonDivergenceOp a b (fun y => c y - lam) h' x =
          nonDivergenceOp a b c h' x - lam * h' x := by
        simp only [nonDivergenceOp_def]; ring
      rw [h5]
      linarith
  · -- boundary maximum: oblique derivative
    have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
    have hp := hset.2.2.2.2.2.1 x₀ hfr
    have hp0 := hset.2.2.2.2.2.2 x₀ hfr
    have hd := Comparison.sum_mul_nonneg_of_isMaxOn hΩs hfr one_pos (y := φ)
      (Dy := fun i x => 1 * Dz i x + ε * Comparison.classD h' i x)
      (hφc.mono inter_subset_left)
      (fun i => ((continuousOn_const.mul (hDzc i)).add
        (continuousOn_const.mul (hDh'c i).continuousOn)).mono inter_subset_left)
      (fun x hx => Comparison.hasFDerivAt_lin (hzd x hx.1)
        ((hh'.differentiable (by norm_num) x).hasFDerivAt.congr_fderiv
          (Comparison.eq_sum_smul_proj _)) 1 ε)
      (fun x hx => hmax hx.1) hp
    rw [Comparison.sum_mul_lin] at hd
    have hB := hzB x₀ hfr
    have hW := hhB x₀ hfr
    simp only [← classD_sub_one h] at hW
    have hzx₀ : z x₀ = m - ε * h' x₀ := by simp only [hmdef, hφdef]; ring
    rw [hzx₀] at hB
    have hh'x₀ : h' x₀ = h x₀ - 1 := rfl
    have e1 : 0 ≤ p0 x₀ * m := mul_nonneg hp0 hm.le
    have e2 : 0 ≤ ε * p0 x₀ := mul_nonneg hε.le hp0
    have e3 : ε * (∑ i, p x₀ i * Comparison.classD h' i x₀ + p0 x₀ * h x₀) < 0 :=
      mul_neg_of_pos_of_neg hε hW
    nlinarith

/-- **Uniqueness for `C¹(Ω̄) ∩ W^{2,N+2}_loc(Ω)` functions, oblique condition.** In the setting
of `exists_nonpos_of_strongOp_nonneg`, for `λ ≥ λ₁`: if `aⁱʲDᵢⱼz + bⁱDᵢz + (c − λ)z = 0` a.e. in
`Ω` and `pⁱDᵢz + p₀z = 0` on `∂Ω`, then `z = 0` on `Ω̄`. -/
theorem exists_eqOn_zero_of_strongOp_eq_zero (hset : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ lam1 : ℝ, ∀ lam : ℝ, lam1 ≤ lam →
      ∀ (z : EuclideanSpace ℝ (Fin N) → ℝ) (Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
        (D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
        ContinuousOn z (closure Ω) → (∀ i, ContinuousOn (Dz i) (closure Ω)) →
        (∀ x ∈ Ω, HasFDerivAt z (∑ i, Dz i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) →
        (∀ x ∈ Ω, ∃ r > 0, ball x r ⊆ Ω ∧
          HasW2pWeakDerivs (ball x r) ((N + 2 : ℕ) : ℝ≥0∞) z Dz D2z) →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b (fun y => c y - lam) z Dz D2z x = 0) →
        (∀ x ∈ frontier Ω, ∑ i, p x i * Dz i x + p0 x * z x = 0) →
        ∀ x ∈ closure Ω, z x = 0 := by
  obtain ⟨lam1, H⟩ := exists_nonpos_of_strongOp_nonneg hset
  refine ⟨lam1, fun lam hlam z Dz D2z hzc hDzc hzd hzW hzL hzB x hx => le_antisymm ?_ ?_⟩
  · exact H lam hlam z Dz D2z hzc hDzc hzd hzW (hzL.mono fun y hy => hy.symm.le)
      (fun y hy => (hzB y hy).le) x hx
  · have h := H lam hlam (fun y => -1 * z y) (fun i y => -1 * Dz i y)
      (fun i j y => -1 * D2z i j y) (continuousOn_const.mul hzc)
      (fun i => continuousOn_const.mul (hDzc i))
      (fun y hy => ((hzd y hy).const_mul (-1)).congr_fderiv (by
        ext v
        simp))
      (fun y hy => by
        obtain ⟨r, hr, hrΩ, hW⟩ := hzW y hy
        exact ⟨r, hr, hrΩ, StrongMax.HasW2pWeakDerivs.const_mul hW (-1)⟩)
      (hzL.mono fun y hy => by rw [StrongMax.strongOp_const_mul, hy, mul_zero])
      (fun y hy => by
        have := hzB y hy
        have e : ∑ i, p y i * (-1 * Dz i y) = -∑ i, p y i * Dz i y := by
          simp [Finset.sum_neg_distrib]
        rw [e]; linarith) x hx
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
