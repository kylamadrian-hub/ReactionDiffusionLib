/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.DomainABPMain
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ClassicalLMP
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# The cutoff step of the boundary local maximum principle (internal)

The analogue of `Ch01KS.contact_pde_le` and `Ch01KS.abp_step` for the contact set
`domainContactSet` of a compact `F ⊆ B̄_ρ(c)`: the localized function
`v = cutoffV c ρ t₁ j u = s^{j+1} ζ^{2j+2} u` is fed into `domain_abp`. On the integration set `E`
of `domain_abp` the gradient bound `‖∇v‖ < v/R'` (`R' ≥ ρ`) replaces the slope bound at a contact
point on the whole sphere used in the interior case (Gilbarg–Trudinger, Theorem 9.20; for the
oblique problem Húska 2006, (3.9), p. 551).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.domain_contact_pde_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch01Huska.domain_abp_step`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Huska

open Filter Function InnerProductSpace Matrix Metric MeasureTheory Set Topology TauCeti TauCeti.PDE
  ReactionDiffusionLib.LamLou.Internal.Ch01KS
open scoped ENNReal Gradient RealInnerProductSpace

variable {n : ℕ}

theorem norm_gradient_eq_norm_fderiv {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} : ‖gradient f x‖ = ‖fderiv ℝ f x‖ := by
  simp [gradient]

/-- The coefficient `A = 2 (2j + 2)(8j + 12 + n) Λ' + j + 1` of the cutoff error term (the
constant `Ch01KS.cutA`). -/
@[expose] def bdryA (n j : ℕ) (Λ' : ℝ) : ℝ :=
  2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' + (j + 1)

theorem contDiff_cutoffV {c : EuclideanSpace ℝ (Fin n)} {ρ t₁ : ℝ} (j : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} (hu : ContDiff ℝ 2 (uncurry u)) :
    ContDiff ℝ 2 (uncurry (cutoffV c ρ t₁ j u)) :=
  contDiff_iff_contDiffAt.2 fun _ => contDiffAt_cutoffV j hu.contDiffAt

/-- **The localized subsolution on the domain contact set.** As `Ch01KS.contact_pde_le`, with the
gradient bound `‖∇v‖ < M/(8R') < v/R'` of the integration set of `domain_abp`. The coefficient
bounds are assumed on the whole ball `B_ρ(c)`, the equation on `interior F`. -/
theorem domain_contact_pde_le (hn : 0 < n) {lam Λ β γ₀ Λ' ρ R' t₁ M : ℝ} (hlam : 0 < lam)
    (j : ℕ) {c : EuclideanSpace ℝ (Fin n)} {F : Set (EuclideanSpace ℝ (Fin n))}
    {u g cc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΛ' : max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + β * ρ + γ₀ * ρ ^ 2 ≤ Λ')
    (hρR : ρ ≤ R') (hF : F ⊆ closedBall c ρ) (hu : ContDiff ℝ 2 (uncurry u))
    (hell : ∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a z.1 z.2 i k * ξ i * ξ k)
    (hbd : ∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
      (∀ i k, |a z.1 z.2 i k| ≤ Λ) ∧ ‖b z.1 z.2‖ ≤ β ∧ |cc z.1 z.2| ≤ γ₀)
    (hpde : ∀ z ∈ interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2), deriv (u z.1) z.2 -
        ∑ i, ∑ k, a z.1 z.2 i k * fderiv ℝ (fderiv ℝ (fun x => u x z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) -
        ∑ i, b z.1 z.2 i * fderiv ℝ (fun x => u x z.2) z.1 (EuclideanSpace.single i 1) -
        cc z.1 z.2 * u z.1 z.2 ≤ g z.1 z.2)
    (hM : ∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2), cutoffV c ρ t₁ j u z.1 z.2 ≤ M)
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz : z ∈ domainContactSet (cutoffV c ρ t₁ j u) F t₁ (t₁ + ρ ^ 2) ∩
      {z | M / 8 < cutoffV c ρ t₁ j u z.1 z.2 ∧
        ‖gradient (fun y ↦ cutoffV c ρ t₁ j u y z.2) z.1‖ < M / (8 * R')}) :
    deriv (cutoffV c ρ t₁ j u z.1) z.2 -
        (∑ i, ∑ k, symmPart (a z.1 z.2) i k *
          hessianMatrix (fun y ↦ cutoffV c ρ t₁ j u y z.2) z.1 i k) ≤
      max (g z.1 z.2) 0 + (2 * (((2 * j : ℕ) : ℝ) + 2) *
        (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' + (j + 1)) / ρ ^ 2 *
        M ^ ((j : ℝ) / (j + 1)) * (max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h => ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
    simp at this
  obtain ⟨⟨hyF, ht, -⟩, hvM8, hgradv⟩ := hz
  set y := z.1
  set t := z.2
  have hzint : z ∈ interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2) := ⟨hyF, ht⟩
  have hρ : 0 < ρ := by
    by_contra h
    push Not at h
    have h1 := interior_mono hF hyF
    rcases h.lt_or_eq with h2 | h2
    · rw [closedBall_eq_empty.2 h2, interior_empty] at h1; exact h1
    · rw [h2, closedBall_zero, interior_singleton] at h1; exact h1
  have hy : y ∈ ball c ρ := by
    have := interior_mono hF hyF
    rwa [interior_closedBall c hρ.ne'] at this
  have hyt : z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2) := ⟨hy, ht⟩
  have hzC : z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2) := ⟨interior_subset hyF, Ioc_subset_Icc_self ht⟩
  set v := cutoffV c ρ t₁ j u with hv
  set s := (t - t₁) / ρ ^ 2 with hs
  set ζ := 1 - ‖y - c‖ ^ 2 / ρ ^ 2 with hζ
  have hs0 : 0 < s := div_pos (by linarith [ht.1]) (by positivity)
  obtain ⟨hζ0, hζ1⟩ := one_sub_norm_sq_sub_div_mem_Ioc hy
  have hvy : v y t = (s * ζ ^ 2) ^ (j + 1) * u y t := cutoffV_eq j u y t
  have hvle : v y t ≤ M := hM z hzC
  have hvM8' : M / 8 < v y t := hvM8
  have hvpos : 0 < v y t := by linarith
  have hu0 : 0 < u y t := by
    have hX : 0 < (s * ζ ^ 2) ^ (j + 1) := by positivity
    rw [hvy] at hvpos
    exact pos_of_mul_pos_right hvpos hX.le
  have hsl : ContDiffAt ℝ 2 (fun x => u x t) y := (contDiff_slice hu t).contDiffAt
  have hslt : DifferentiableAt ℝ (u y) t :=
    (contDiff_slice_time hu y).differentiable (by norm_num) t
  have hvsl : ContDiffAt ℝ 2 (fun x => v x t) y :=
    (contDiff_slice (v := v) (contDiff_cutoffV j hu) t).contDiffAt
  -- the gradient bound from the integration set
  set W : EuclideanSpace ℝ (Fin n) → ℝ :=
    (fun z ↦ (1 - ‖z - c‖ ^ 2 / ρ ^ 2) ^ (2 * j + 2)) * fun x => u x t with hW
  have hσ : 0 < s ^ (j + 1) := by positivity
  have hvW : (fun x => v x t) = s ^ (j + 1) • W := by
    funext x; simp [hv, cutoffV, W, hs]
  have hWy : v y t = s ^ (j + 1) * W y := by
    have := congrFun hvW y; simpa using this
  have hgradW : ‖fderiv ℝ W y‖ * R' < W y := by
    have h1 : ‖fderiv ℝ (fun x => v x t) y‖ = s ^ (j + 1) * ‖fderiv ℝ W y‖ := by
      rw [hvW, fderiv_const_smul_field, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hσ.le]
    rw [norm_gradient_eq_norm_fderiv, h1] at hgradv
    have hR' : 0 < R' := hρ.trans_le hρR
    have h2 : s ^ (j + 1) * ‖fderiv ℝ W y‖ * R' < v y t := by
      have h3 : s ^ (j + 1) * ‖fderiv ℝ W y‖ * R' < M / (8 * R') * R' :=
        mul_lt_mul_of_pos_right hgradv hR'
      have h4 : M / (8 * R') * R' = M / 8 := by field_simp
      linarith
    rw [hWy] at h2
    nlinarith
  have hgrad : ‖fderiv ℝ W y‖ * (ρ - ‖y - c‖) ≤ W y := by
    have h1 : ρ - ‖y - c‖ ≤ R' := by linarith [norm_nonneg (y - c)]
    have h2 : 0 ≤ ρ - ‖y - c‖ := by
      have := mem_ball_iff_norm.mp hy; linarith
    nlinarith [norm_nonneg (fderiv ℝ W y)]
  -- ellipticity at time `t`
  have hellt : UniformlyEllipticOn (ball c ρ) (fun x => a x t) lam
      (max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)) := by
    refine uniformlyEllipticOn_of_bounds' hlam (fun x hx ξ => hell (x, t) ⟨hx, ht⟩ ξ)
      (fun x hx i k => (hbd (x, t) ⟨hx, ht⟩).1 i k)
  have hcut := parabolic_cutoff_le (a := a) (b := b) (cc := cc) (g := g) (u := u) (t₁ := t₁) j
    hellt (hbd z hyt).2.1 (hbd z hyt).2.2 hΛ' hy ht hsl hslt (hpde z hzint) hu0.le
    (by simpa [W] using hgrad)
  have hHs : (hessianMatrix (fun x => v x t) y).IsSymm := hessianMatrix_isSymm hvsl
  rw [sum_symmPart_mul_of_isSymm _ _ hHs]
  simp only [hessianMatrix_apply]
  refine hcut.trans ?_
  simp only [Fintype.card_fin] at hcut ⊢
  have hX : 0 ≤ s * ζ ^ 2 := by positivity
  have hkey : s ^ j * ζ ^ (2 * j) * u y t ≤
      M ^ ((j : ℝ) / (j + 1)) * (max (u y t) 0) ^ ((1 : ℝ) / (j + 1)) := by
    have e : s ^ j * ζ ^ (2 * j) * u y t = (s * ζ ^ 2) ^ j * u y t := by
      rw [mul_pow, ← pow_mul, mul_comm 2 j]
    rw [e, pow_mul_eq_rpow hX hu0.le, ← hvy, max_eq_left hu0.le]
    have hvM : v y t ≤ M := hM z hzC
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hvpos.le hvM (by positivity)) (Real.rpow_nonneg hu0.le _)
  have hA : 0 ≤ (2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' +
      (j + 1)) / ρ ^ 2 := by
    have : 0 ≤ Λ' := by
      have h1 := le_max_left lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)
      have hβ : 0 ≤ β := (norm_nonneg _).trans (hbd z hyt).2.1
      have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hbd z hyt).2.2
      nlinarith
    positivity
  have := mul_le_mul_of_nonneg_left hkey hA
  calc max (g y t) 0 + (2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' +
        (j + 1)) / ρ ^ 2 * s ^ j * ζ ^ (2 * j) * u y t
      = max (g y t) 0 + (2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' +
        (j + 1)) / ρ ^ 2 * (s ^ j * ζ ^ (2 * j) * u y t) := by ring
    _ ≤ _ := by linarith

/-- **The ABP step on `F × (t₁, t₁ + ρ²]`.** With `v = cutoffV c ρ t₁ j u`, `M = max v > 0`
attained at `z⋆ ∈ F × [t₁, t₁ + ρ²]`, and the lateral exclusion condition for `v`:
`M^{n+1} ≤ C Rⁿ 2^{n+1} (∫_O (g⁺)^{n+1} + (A ρ⁻² M^θ)^{n+1} ∫_O (u⁺)^q)`,
`O = interior F × (t₁, t₁ + ρ²]`. -/
theorem domain_abp_step (hn : 0 < n) {lam Λ β γ₀ Λ' ρ R' t₁ : ℝ} (hlam : 0 < lam)
    (hρ : 0 < ρ) (hρR : ρ ≤ R') (j : ℕ) {c : EuclideanSpace ℝ (Fin n)}
    {F : Set (EuclideanSpace ℝ (Fin n))} (hFc : IsCompact F) (hF : F ⊆ closedBall c ρ)
    {u g cc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΛ' : max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + β * ρ + γ₀ * ρ ^ 2 ≤ Λ')
    (hu : ContDiff ℝ 2 (uncurry u))
    (hell : ∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a z.1 z.2 i k * ξ i * ξ k)
    (hbd : ∀ z ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
      (∀ i k, |a z.1 z.2 i k| ≤ Λ) ∧ ‖b z.1 z.2‖ ≤ β ∧ |cc z.1 z.2| ≤ γ₀)
    (hpde : ∀ z ∈ interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2), deriv (u z.1) z.2 -
        ∑ i, ∑ k, a z.1 z.2 i k * fderiv ℝ (fderiv ℝ (fun x => u x z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) -
        ∑ i, b z.1 z.2 i * fderiv ℝ (fun x => u x z.2) z.1 (EuclideanSpace.single i 1) -
        cc z.1 z.2 * u z.1 z.2 ≤ g z.1 z.2)
    {zs : EuclideanSpace ℝ (Fin n) × ℝ} (hzs : zs ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2))
    (hmax : ∀ z ∈ F ×ˢ Icc t₁ (t₁ + ρ ^ 2),
      cutoffV c ρ t₁ j u z.1 z.2 ≤ cutoffV c ρ t₁ j u zs.1 zs.2)
    (hMpos : 0 < cutoffV c ρ t₁ j u zs.1 zs.2)
    (hexcl : ∀ x ∈ F, x ∉ interior F → ∀ t ∈ Ioc t₁ (t₁ + ρ ^ 2),
      ∀ ξ : EuclideanSpace ℝ (Fin n), ‖ξ‖ < cutoffV c ρ t₁ j u zs.1 zs.2 / (8 * R') →
      cutoffV c ρ t₁ j u zs.1 zs.2 / 8 < cutoffV c ρ t₁ j u x t →
      (∀ y ∈ F, cutoffV c ρ t₁ j u y t ≤ cutoffV c ρ t₁ j u x t + ⟪ξ, y - x⟫) → False) :
    ENNReal.ofReal (cutoffV c ρ t₁ j u zs.1 zs.2 ^ (n + 1)) ≤
      ENNReal.ofReal (domainAbpC n lam * R' ^ n) * (2 ^ (n + 1) *
        ((∫⁻ z in interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
            ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1))) +
          ENNReal.ofReal ((bdryA n j Λ' / ρ ^ 2 *
            cutoffV c ρ t₁ j u zs.1 zs.2 ^ ((j : ℝ) / (j + 1))) ^ (n + 1)) *
          ∫⁻ z in interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2),
            ENNReal.ofReal (max (u z.1 z.2) 0 ^ (((n : ℝ) + 1) / (j + 1))))) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h => ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
    simp at this
  set v := cutoffV c ρ t₁ j u with hv
  set M := v zs.1 zs.2 with hMdef
  set O := interior F ×ˢ Ioc t₁ (t₁ + ρ ^ 2) with hO
  set A := bdryA n j Λ' with hAdef
  set Fr : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun x t => max (g x t) 0 +
    A / ρ ^ 2 * M ^ ((j : ℝ) / (j + 1)) * (max (u x t) 0) ^ ((1 : ℝ) / (j + 1)) with hFr
  have hintF : interior F ⊆ ball c ρ := by
    have := interior_mono hF; rwa [interior_closedBall c hρ.ne'] at this
  have hts : zs.2 ∈ Ioc t₁ (t₁ + ρ ^ 2) := by
    refine ⟨lt_of_le_of_ne hzs.2.1 fun h => ?_, hzs.2.2⟩
    have h0 : v zs.1 zs.2 = 0 := by
      rw [hv, show zs.2 = t₁ from h.symm]
      exact cutoffV_bottom j u zs.1
    linarith
  have hABP := domain_abp (v := v) (a := fun x t => symmPart (a x t)) (f := Fr) (x₀ := c)
    (xs := zs.1) (ts := zs.2) (F := F) (t₁ := t₁) (t₂ := t₁ + ρ ^ 2) (R := R')
    hn (hρ.trans_le hρR) hlam (contDiff_cutoffV j hu) hFc
    (hF.trans (closedBall_subset_closedBall hρR)) (fun x _ => (cutoffV_bottom j u x).le)
    hzs.1 hts hMpos hexcl
    (fun z _ => symmPart_isSymm _)
    (fun z hz ξ => by
      rw [sum_symmPart_quad]
      exact hell z ⟨hintF hz.1.1, hz.1.2.1⟩ ξ)
    (fun z hz => domain_contact_pde_le hn hlam j hΛ' hρR hF hu hell hbd hpde
      (fun z hz => hmax z hz) hz)
  set q : ℝ := ((n : ℝ) + 1) / (j + 1) with hq
  set K1 : ℝ := (A / ρ ^ 2 * M ^ ((j : ℝ) / (j + 1))) ^ (n + 1) with hK1
  have hΛ'0 : 0 ≤ Λ' := by
    have h1 := le_max_left lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)
    have hz : (c, t₁ + ρ ^ 2) ∈ ball c ρ ×ˢ Ioc t₁ (t₁ + ρ ^ 2) :=
      ⟨mem_ball_self hρ, by constructor <;> nlinarith [sq_pos_of_pos hρ]⟩
    have hβ : 0 ≤ β := (norm_nonneg _).trans (hbd _ hz).2.1
    have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hbd _ hz).2.2
    nlinarith
  have hA0 : 0 ≤ A := by simp only [hAdef, bdryA]; positivity
  have hF0 : ∀ x t, 0 ≤ Fr x t := fun x t => by simp only [hFr]; positivity
  have hpt : ∀ z : EuclideanSpace ℝ (Fin n) × ℝ,
      ENNReal.ofReal ((max (Fr z.1 z.2) 0) ^ (n + 1)) ≤
        2 ^ (n + 1) * (ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1)) +
          ENNReal.ofReal K1 * ENNReal.ofReal (max (u z.1 z.2) 0 ^ q)) := by
    intro z
    rw [max_eq_left (hF0 _ _)]
    have hu0 : 0 ≤ max (u z.1 z.2) 0 := le_max_right _ _
    have hsplit : (A / ρ ^ 2 * M ^ ((j : ℝ) / (j + 1)) *
        (max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1))) ^ (n + 1) =
        K1 * max (u z.1 z.2) 0 ^ q := by
      rw [mul_pow, hK1, ← Real.rpow_natCast ((max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1))),
        ← Real.rpow_mul hu0, hq]
      congr 2
      push_cast
      field_simp
    have hb := add_pow_le_two_pow_mul (le_max_right (g z.1 z.2) 0)
      (show 0 ≤ A / ρ ^ 2 * M ^ ((j : ℝ) / (j + 1)) * (max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1))
        by positivity) n
    rw [hsplit] at hb
    have hK10 : 0 ≤ K1 := by simp only [hK1]; positivity
    rw [← ENNReal.ofReal_mul hK10, ← ENNReal.ofReal_add (by positivity) (by positivity),
      show (2 : ℝ≥0∞) ^ (n + 1) = ENNReal.ofReal (2 ^ (n + 1)) by
        rw [ENNReal.ofReal_pow (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hb
  have hsub : domainContactSet v F t₁ (t₁ + ρ ^ 2) ∩
      {z | M / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (8 * R')} ⊆ O :=
    fun z hz => ⟨hz.1.1, hz.1.2.1⟩
  have hOm : MeasurableSet O := isOpen_interior.measurableSet.prod measurableSet_Ioc
  have hmeas : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) × ℝ =>
      ENNReal.ofReal K1 * ENNReal.ofReal (max (u z.1 z.2) 0 ^ q)) (volume.restrict O) := by
    have hq0 : 0 ≤ q := by positivity
    have h1 : Continuous (fun z : EuclideanSpace ℝ (Fin n) × ℝ => max (u z.1 z.2) 0 ^ q) :=
      ((continuous_id.max continuous_const).comp hu.continuous).rpow_const
        fun _ => Or.inr hq0
    exact (h1.measurable.ennreal_ofReal.const_mul _).aemeasurable
  calc ENNReal.ofReal (M ^ (n + 1))
      ≤ ENNReal.ofReal (domainAbpC n lam * R' ^ n) *
          ∫⁻ z in domainContactSet v F t₁ (t₁ + ρ ^ 2) ∩
            {z | M / 8 < v z.1 z.2 ∧ ‖gradient (fun y ↦ v y z.2) z.1‖ < M / (8 * R')},
            ENNReal.ofReal ((max (Fr z.1 z.2) 0) ^ (n + 1)) := hABP
    _ ≤ ENNReal.ofReal (domainAbpC n lam * R' ^ n) *
          ∫⁻ z in O, ENNReal.ofReal ((max (Fr z.1 z.2) 0) ^ (n + 1)) := by
        gcongr
    _ ≤ ENNReal.ofReal (domainAbpC n lam * R' ^ n) *
          ∫⁻ z in O, 2 ^ (n + 1) * (ENNReal.ofReal (max (g z.1 z.2) 0 ^ (n + 1)) +
            ENNReal.ofReal K1 * ENNReal.ofReal (max (u z.1 z.2) 0 ^ q)) := by
        gcongr with z
        exact hpt z
    _ = _ := by
        rw [lintegral_const_mul' _ _ (by simp), lintegral_add_right' _ hmeas,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end ReactionDiffusionLib.LamLou.Internal.Ch01Huska

end
