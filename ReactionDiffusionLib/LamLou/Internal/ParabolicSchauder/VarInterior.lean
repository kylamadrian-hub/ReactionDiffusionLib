/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.VarIdentify
public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.VarProduct
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.LinearAlgebra.Matrix.ToQuadraticForm

/-!
# Interior Schauder regularity with variable Hölder coefficients (internal)

Let `u ∈ C^{2,1}(U)` solve `u_t = aⁱʲ ∂ᵢ∂ⱼu + bⁱ ∂ᵢu + c u + f` in `U ⊆ ℝ^N × ℝ`, and let
`a, b, c, f` be parabolically `α`-Hölder (`0 < α < 1`) on the box
`K = B̄(x₀, 3r) × [t₀ − 3h, t₀ + h] ⊆ U`, with `a` uniformly elliptic on `K`. Then on the
cylinder `B(x₀, r) × (t₀ − h, t₀ + h)` the function `u` coincides with an element of Tau Ceti's
`C_b^{2+α,1+α/2}(ℝ^N × [0, 3h])` (time shifted by `t₀ − 2h`); in particular its spatial Hessian
and time derivative are parabolically `α`-Hölder there.

Proof (localization, no mollification): `w = ψ(x) ζ(t) u` with bump functions `ψ` (`= 1` on
`B̄(x₀, r)`, supported in `B(x₀, 3r/2)`) and `ζ` (`= 1` on `[t₀ − h, t₀ + h]`, `= 0` at
`t₀ − 2h`) solves on `ℝ^N × [t₀ − 2h, t₀ + h]` the equation with the extended coefficients
`ã = θ a + (1 − θ) I`, `b̃ = θ b`, `c̃ = θ c` (`θ` a bump `= 1` on `B̄(x₀, 2r)`) and the source
`g = ψζ f + ψζ' u − ζ ∂ᵢⱼψ aⁱʲ u − ζ ∂ᵢψ bⁱ u − ζ (∂ᵢψ aⁱʲ ∂ⱼu + ∂ⱼψ aⁱʲ ∂ᵢu)`, which is
parabolically Hölder (`VarDeriv`: `D u` is parabolically Lipschitz). Then
`exists_parabolicC2Holder_eq` (Tau Ceti's Cauchy problem and comparison principle) applies.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.exists_parabolicC2Holder_local`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Set Metric Filter Topology TauCeti TauCeti.ParabolicSpaceTime TauCeti.ParabolicC2HolderSpace
  ReactionDiffusionLib.ParabolicEmbedding
open scoped NNReal

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin N)

local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

theorem quadForm_eq_sum (M : Matrix (Fin N) (Fin N) ℝ) (ξ : E) :
    M.toQuadraticForm' ξ = ∑ i, ∑ j, M i j * ξ i * ξ j := by
  rw [Matrix.toQuadraticForm'_apply]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- The algebraic identity behind the localized equation. -/
theorem near_identity {ι : Type*} [Fintype ι] (ψx ζt ζ't ux ut fx cx : ℝ) (P b Du : ι → ℝ)
    (Q a D2 : ι → ι → ℝ)
    (heq : ut = ∑ i, ∑ j, a i j * D2 i j + ∑ i, b i * Du i + cx * ux + fx) :
    ψx * ζ't * ux + ψx * ζt * ut =
      ∑ i, ∑ j, a i j * (ζt * (ψx * D2 i j + P i * Du j + P j * Du i + ux * Q i j)) +
        ∑ i, b i * (ζt * (P i * ux + ψx * Du i)) + cx * (ψx * ζt * ux) +
        (ψx * ζt * fx + ψx * ζ't * ux - ∑ i, ∑ j, Q i j * ζt * (a i j * ux) -
          ∑ i, P i * ζt * (b i * ux) -
          ∑ i, ∑ j, (P i * ζt * (a i j * Du j) + P j * ζt * (a i j * Du i))) := by
  have h1 : ∑ i, ∑ j, a i j * (ζt * (ψx * D2 i j + P i * Du j + P j * Du i + ux * Q i j)) =
      ψx * ζt * ∑ i, ∑ j, a i j * D2 i j +
        ∑ i, ∑ j, (P i * ζt * (a i j * Du j) + P j * ζt * (a i j * Du i)) +
        ∑ i, ∑ j, Q i j * ζt * (a i j * ux) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i, b i * (ζt * (P i * ux + ψx * Du i)) =
      ψx * ζt * ∑ i, b i * Du i + ∑ i, P i * ζt * (b i * ux) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h1, h2, heq]
  ring

/-- Smooth compactly supported functions on `E`: the function and its first and second partial
derivatives are Lipschitz and bounded, and vanish off the topological support. -/
theorem bump_facts {ψ : E → ℝ} (hψ : ContDiff ℝ 3 ψ) (hs : HasCompactSupport ψ) :
    (∃ L B : ℝ, 0 ≤ L ∧ (∀ x y, |ψ x - ψ y| ≤ L * ‖x - y‖) ∧ ∀ x, |ψ x| ≤ B) ∧
    (∀ i, ∃ L B : ℝ, 0 ≤ L ∧ (∀ x y, |fderiv ℝ ψ x (𝐞 i) - fderiv ℝ ψ y (𝐞 i)| ≤ L * ‖x - y‖) ∧
      ∀ x, |fderiv ℝ ψ x (𝐞 i)| ≤ B) ∧
    (∀ i j, ∃ L B : ℝ, 0 ≤ L ∧ (∀ x y, |fderiv ℝ (fderiv ℝ ψ) x (𝐞 i) (𝐞 j) -
      fderiv ℝ (fderiv ℝ ψ) y (𝐞 i) (𝐞 j)| ≤ L * ‖x - y‖) ∧
      ∀ x, |fderiv ℝ (fderiv ℝ ψ) x (𝐞 i) (𝐞 j)| ≤ B) := by
  refine ⟨exists_lip_bdd (hψ.of_le (by norm_num)) hs, fun i ↦ ?_, fun i j ↦ ?_⟩
  · exact exists_lip_bdd (ψ := fun x ↦ fderiv ℝ ψ x (𝐞 i))
      ((contDiff_fderiv_apply (n := 2) hψ _).of_le (by norm_num))
      (hasCompactSupport_fderiv_apply hs _)
  · have h2 : ContDiff ℝ 1 (fderiv ℝ (fderiv ℝ ψ)) :=
      (hψ.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1) (by norm_num)
    exact exists_lip_bdd (ψ := fun x ↦ fderiv ℝ (fderiv ℝ ψ) x (𝐞 i) (𝐞 j))
      ((h2.clm_apply contDiff_const).clm_apply contDiff_const)
      (((hs.fderiv (𝕜 := ℝ)).fderiv (𝕜 := ℝ)).comp_left
        (g := fun L : E →L[ℝ] E →L[ℝ] ℝ ↦ L (𝐞 i) (𝐞 j)) rfl)

/-- **Interior Schauder regularity with variable coefficients (local form).** See the module
docstring. The solution `v ∈ C_b^{2+α,1+α/2}(ℝ^N × [0, T])`, `T = 3h`, satisfies
`v(x, τ) = u(x, τ + t₀ − 2h)` for `x ∈ B(x₀, r)` and `τ + t₀ − 2h ∈ (t₀ − h, t₀ + h)`. -/
theorem exists_parabolicC2Holder_local {U : Set (E × ℝ)} {u c f : E × ℝ → ℝ}
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} (hu : IsC21On U u)
    {x₀ : E} {t₀ r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    (hK : closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h) ⊆ U)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1)
    (ha : ∀ i j, ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h))
      fun X ↦ a X i j)
    (hb : ∀ i, ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h))
      fun X ↦ b X i)
    (hc : ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h)) c)
    (hf : ParHolderOn α (closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h)) f)
    (hell : ∃ lam : ℝ, 0 < lam ∧ ∀ X ∈ closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h),
      ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (heq : ∀ X ∈ U, deriv (fun s ↦ u (X.1, s)) X.2 =
      ∑ i, ∑ j, a X i j * fderiv ℝ (fderiv ℝ fun y ↦ u (y, X.2)) X.1 (𝐞 i) (𝐞 j) +
        ∑ i, b X i * fderiv ℝ (fun y ↦ u (y, X.2)) X.1 (𝐞 i) + c X * u X + f X) :
    ∃ (T : ℝ≥0) (hT : (0 : ℝ) < T), (T : ℝ) = 3 * h ∧
      ∃ v : ParabolicC2HolderSpace α E ℝ hT, ∀ x ∈ ball x₀ r, ∀ t ∈ Ioo (t₀ - h) (t₀ + h),
        ∀ τ : Icc (0 : ℝ) T, (τ : ℝ) = t - (t₀ - 2 * h) → v (slabMk x τ) = u (x, t) := by
  classical
  obtain ⟨lam, hlam, hell'⟩ := hell
  have hαr : (0 : ℝ) < α := by exact_mod_cast hα₀
  have hα1r : (α : ℝ) ≤ 1 := by exact_mod_cast hα₁.le
  set K := closedBall x₀ (3 * r) ×ˢ Icc (t₀ - 3 * h) (t₀ + h) with hKdef
  set S' := closedBall x₀ (3 * r / 2) ×ˢ Icc (t₀ - 3 * h) (t₀ + h) with hS'def
  have hS'K : S' ⊆ K := prod_mono (closedBall_subset_closedBall (by linarith)) le_rfl
  set t₁ := t₀ - 2 * h with ht₁
  set T : ℝ≥0 := ⟨3 * h, by positivity⟩ with hTdef
  have hTr : (T : ℝ) = 3 * h := rfl
  have hT : (0 : ℝ) < T := by rw [hTr]; positivity
  set A : Set (E × ℝ) := univ ×ˢ Icc t₁ (t₁ + T) with hAdef
  have hAt : ∀ X ∈ A, X.2 ∈ Icc (t₀ - 3 * h) (t₀ + h) := fun X hX ↦
    ⟨by linarith [hX.2.1], by linarith [hX.2.2]⟩
  have hAK : ∀ X ∈ A, dist X.1 x₀ ≤ 3 * r → X ∈ K := fun X hX hd ↦
    ⟨mem_closedBall.2 hd, hAt X hX⟩
  have hKc : IsCompact K := (isCompact_closedBall x₀ _).prod isCompact_Icc
  have hKdiam : ∀ X ∈ K, ∀ Y ∈ K, parabolicDist X Y ≤ 6 * r + Real.sqrt (4 * h) := by
    intro X hX Y hY
    have hx : ‖X.1 - Y.1‖ ≤ 6 * r := by
      have h1 := mem_closedBall.1 hX.1
      have h2 := mem_closedBall.1 hY.1
      rw [← dist_eq_norm]
      linarith [dist_triangle_right X.1 Y.1 x₀]
    have ht : Real.sqrt |X.2 - Y.2| ≤ Real.sqrt (4 * h) := by
      apply Real.sqrt_le_sqrt
      rw [abs_le]
      constructor <;> linarith [hX.2.1, hX.2.2, hY.2.1, hY.2.2]
    exact max_le (hx.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _)))
      (ht.trans (le_add_of_nonneg_left (by positivity)))
  -- bounds and Hölder continuity of `u` and `D u`
  obtain ⟨M₀, M₁, MD, M₂, h₀, h₁, hD, h₂⟩ := exists_bounds_of_isC21On hu hKc hK
  have hX₀K : (x₀, t₀) ∈ K :=
    ⟨mem_closedBall_self (by positivity), by constructor <;> linarith⟩
  have hM₀ : 0 ≤ M₀ := (abs_nonneg _).trans (h₀ _ hX₀K)
  have huH : ParHolderOn α K u := parHolderOn_of_isC21On hu hαr hα1r hK h₀ h₁ hD
  have huB : BddOn K u := ⟨M₀, h₀⟩
  have hDuK : ∀ j, ∀ X ∈ K, |fderiv ℝ (fun z ↦ u (z, X.2)) X.1 (𝐞 j)| ≤ MD := fun j X hX ↦ by
    have hle := (fderiv ℝ (fun z ↦ u (z, X.2)) X.1).le_opNorm (𝐞 j)
    rw [Real.norm_eq_abs] at hle
    refine hle.trans ?_
    simpa using hD X hX
  have hDuH : ∀ j, ParHolderOn α S' fun X ↦ fderiv ℝ (fun z ↦ u (z, X.2)) X.1 (𝐞 j) := by
    intro j
    have := parHolderOn_fderiv_apply hu (R := 3 * r) (by positivity) hαr hα1r hK h₂ h₁
      (v := 𝐞 j) (by simp) (hDuK j)
    simpa [hS'def, mul_div_assoc] using this
  have hDuB : ∀ j, BddOn S' fun X ↦ fderiv ℝ (fun z ↦ u (z, X.2)) X.1 (𝐞 j) := fun j ↦
    ⟨MD, fun X hX ↦ hDuK j X (hS'K hX)⟩
  have hαnn : (0 : ℝ) ≤ α := hαr.le
  have haB : ∀ i j, BddOn K fun X ↦ a X i j := fun i j ↦ (ha i j).bddOn hαnn hKdiam
  have hbB : ∀ i, BddOn K fun X ↦ b X i := fun i ↦ (hb i).bddOn hαnn hKdiam
  have hcB : BddOn K c := hc.bddOn hαnn hKdiam
  have hfB : BddOn K f := hf.bddOn hαnn hKdiam
  -- cut-off functions
  let η : ContDiffBump x₀ := ⟨r, 3 * r / 2, hr, by linarith⟩
  let θb : ContDiffBump x₀ := ⟨2 * r, 3 * r, by positivity, by linarith⟩
  let ζb : ContDiffBump t₀ := ⟨h, 2 * h, hh, by linarith⟩
  set ψ : E → ℝ := fun x ↦ η x with hψdef
  set θ : E → ℝ := fun x ↦ θb x with hθdef
  set ζ : ℝ → ℝ := fun t ↦ ζb t with hζdef
  have hψ3 : ContDiff ℝ 3 ψ := η.contDiff
  have hψs : HasCompactSupport ψ := η.hasCompactSupport
  have hψ1 : ∀ x ∈ closedBall x₀ r, ψ x = 1 := fun x hx ↦ η.one_of_mem_closedBall hx
  have hψ0 : ∀ x, 3 * r / 2 ≤ dist x x₀ → ψ x = 0 := fun x hx ↦ η.zero_of_le_dist hx
  have hψts : ∀ x, 3 * r / 2 < dist x x₀ → x ∉ tsupport ψ := fun x hx hmem ↦ by
    have : x ∈ closedBall x₀ (3 * r / 2) := by
      have h' : tsupport ψ = closedBall x₀ (3 * r / 2) := η.tsupport_eq
      rwa [h'] at hmem
    exact absurd (mem_closedBall.1 this) (not_le.2 hx)
  have hψI : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x ↦ ⟨η.nonneg, η.le_one⟩
  have hθ1c : ContDiff ℝ 1 θ := θb.contDiff
  have hθs : HasCompactSupport θ := θb.hasCompactSupport
  have hθ1 : ∀ x ∈ closedBall x₀ (2 * r), θ x = 1 := fun x hx ↦ θb.one_of_mem_closedBall hx
  have hθ0 : ∀ x, 3 * r ≤ dist x x₀ → θ x = 0 := fun x hx ↦ θb.zero_of_le_dist hx
  have hθI : ∀ x, 0 ≤ θ x ∧ θ x ≤ 1 := fun x ↦ ⟨θb.nonneg, θb.le_one⟩
  have hζ2 : ContDiff ℝ 2 ζ := ζb.contDiff
  have hζs : HasCompactSupport ζ := ζb.hasCompactSupport
  have hζ1 : ∀ t ∈ closedBall t₀ h, ζ t = 1 := fun t ht ↦ ζb.one_of_mem_closedBall ht
  have hζt₁ : ζ t₁ = 0 := ζb.zero_of_le_dist (by
    change 2 * h ≤ dist t₁ t₀
    rw [Real.dist_eq, ht₁, show t₀ - 2 * h - t₀ = -(2 * h) by ring, abs_neg,
      abs_of_pos (by positivity)])
  have hζI : ∀ t, 0 ≤ ζ t ∧ ζ t ≤ 1 := fun t ↦ ⟨ζb.nonneg, ζb.le_one⟩
  have hζ'c : ContDiff ℝ 1 (deriv ζ) := (contDiff_succ_iff_deriv.1 hζ2).2.2
  have hζ's : HasCompactSupport (deriv ζ) := hζs.deriv
  obtain ⟨⟨Lψ, Bψ, hLψ, hψL, hψB⟩, hP, hQ⟩ := bump_facts hψ3 hψs
  obtain ⟨Lζ, Bζ, hLζ, hζL, hζB⟩ := exists_lip_bdd (hζ2.of_le (by norm_num)) hζs
  obtain ⟨Lζ', Bζ', hLζ', hζ'L, hζ'B⟩ := exists_lip_bdd hζ'c hζ's
  obtain ⟨Lθ, Bθ, hLθ, hθL, hθB⟩ := exists_lip_bdd hθ1c hθs
  have h1L : ∀ s t : ℝ, |(fun _ : ℝ ↦ (1 : ℝ)) s - (fun _ : ℝ ↦ (1 : ℝ)) t| ≤ 0 * ‖s - t‖ :=
    fun s t ↦ by simp
  have h1B : ∀ t : ℝ, |(fun _ : ℝ ↦ (1 : ℝ)) t| ≤ 1 := fun t ↦ by simp
  set Pf : Fin N → E → ℝ := fun i x ↦ fderiv ℝ ψ x (𝐞 i) with hPf
  set Qf : Fin N → Fin N → E → ℝ := fun i j x ↦ fderiv ℝ (fderiv ℝ ψ) x (𝐞 i) (𝐞 j) with hQf
  have hPf0 : ∀ i x, 3 * r / 2 < dist x x₀ → Pf i x = 0 := fun i x hx ↦ by
    simp [hPf, fderiv_eq_zero_of_notMem_tsupport (hψts x hx)]
  have hQf0 : ∀ i j x, 3 * r / 2 < dist x x₀ → Qf i j x = 0 := fun i j x hx ↦ by
    simp [hQf, fderiv_fderiv_eq_zero_of_notMem_tsupport (hψts x hx)]
  -- multiplication by a cut-off supported in `B(x₀, 3r/2)`
  have hcut : ∀ (φ : E → ℝ) (z : ℝ → ℝ) (L₁ B₁ L₂ B₂ : ℝ), 0 ≤ L₁ → 0 ≤ L₂ →
      (∀ x y, |φ x - φ y| ≤ L₁ * ‖x - y‖) → (∀ x, |φ x| ≤ B₁) →
      (∀ s t, |z s - z t| ≤ L₂ * ‖s - t‖) → (∀ t, |z t| ≤ B₂) →
      (∀ x, 3 * r / 2 < dist x x₀ → φ x = 0) → ∀ F : E × ℝ → ℝ,
      ParHolderOn α S' F → BddOn S' F →
      ParHolderOn α A (fun X ↦ φ X.1 * z X.2 * F X) ∧
        BddOn A (fun X ↦ φ X.1 * z X.2 * F X) := by
    intro φ z L₁ B₁ L₂ B₂ hL₁ hL₂ hφL hφB hzL hzB hφ0 F hF hFB
    obtain ⟨hH, hB⟩ := parHolderOn_mul_cutoff hαr hα1r hL₁ hL₂ hφL hφB hzL hzB A
    have hvan : ∀ X ∈ A, X ∉ S' → φ X.1 * z X.2 = 0 := fun X hX hXS ↦ by
      have hd : 3 * r / 2 < dist X.1 x₀ := by
        by_contra hle
        exact hXS ⟨mem_closedBall.2 (not_lt.1 hle), hAt X hX⟩
      simp [hφ0 X.1 hd]
    refine ⟨ParHolderOn.cutoff_mul hH hB hvan hF hFB, ?_⟩
    obtain ⟨M, hM⟩ := hFB
    obtain ⟨P, hP'⟩ := hB
    refine ⟨|P| * |M|, fun X hX ↦ ?_⟩
    beta_reduce
    by_cases hXS : X ∈ S'
    · rw [abs_mul]
      exact mul_le_mul ((hP' X hX).trans (le_abs_self _)) ((hM X hXS).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
    · rw [hvan X hX hXS, zero_mul, abs_zero]
      positivity
  have hψ0' : ∀ x, 3 * r / 2 < dist x x₀ → ψ x = 0 := fun x hx ↦ hψ0 x hx.le
  -- the source
  set Du : Fin N → E × ℝ → ℝ := fun j X ↦ fderiv ℝ (fun z ↦ u (z, X.2)) X.1 (𝐞 j) with hDu
  set g : E × ℝ → ℝ := fun X ↦ ψ X.1 * ζ X.2 * f X + ψ X.1 * deriv ζ X.2 * u X -
      ∑ i, ∑ j, Qf i j X.1 * ζ X.2 * (a X i j * u X) -
      ∑ i, Pf i X.1 * ζ X.2 * (b X i * u X) -
      ∑ i, ∑ j, (Pf i X.1 * ζ X.2 * (a X i j * Du j X) + Pf j X.1 * ζ X.2 * (a X i j * Du i X))
    with hg
  have huS : ParHolderOn α S' u := huH.mono hS'K
  have huBS : BddOn S' u := huB.mono hS'K
  have haS : ∀ i j, ParHolderOn α S' fun X ↦ a X i j := fun i j ↦ (ha i j).mono hS'K
  have haBS : ∀ i j, BddOn S' fun X ↦ a X i j := fun i j ↦ (haB i j).mono hS'K
  have hbS : ∀ i, ParHolderOn α S' fun X ↦ b X i := fun i ↦ (hb i).mono hS'K
  have hbBS : ∀ i, BddOn S' fun X ↦ b X i := fun i ↦ (hbB i).mono hS'K
  have hgHB : ParHolderOn α A g ∧ BddOn A g := by
    have t1 := hcut ψ ζ Lψ Bψ Lζ Bζ hLψ hLζ hψL hψB hζL hζB hψ0' f (hf.mono hS'K)
      (hfB.mono hS'K)
    have t2 := hcut ψ (deriv ζ) Lψ Bψ Lζ' Bζ' hLψ hLζ' hψL hψB hζ'L hζ'B hψ0' u huS huBS
    have t3 : ∀ i j, ParHolderOn α A (fun X ↦ Qf i j X.1 * ζ X.2 * (a X i j * u X)) ∧
        BddOn A (fun X ↦ Qf i j X.1 * ζ X.2 * (a X i j * u X)) := fun i j ↦ by
      obtain ⟨L, B, hL, hLL, hBB⟩ := hQ i j
      exact hcut (Qf i j) ζ L B Lζ Bζ hL hLζ hLL hBB hζL hζB (hQf0 i j) _
        ((haS i j).mul huS (haBS i j) huBS) ((haBS i j).mul huBS)
    have t4 : ∀ i, ParHolderOn α A (fun X ↦ Pf i X.1 * ζ X.2 * (b X i * u X)) ∧
        BddOn A (fun X ↦ Pf i X.1 * ζ X.2 * (b X i * u X)) := fun i ↦ by
      obtain ⟨L, B, hL, hLL, hBB⟩ := hP i
      exact hcut (Pf i) ζ L B Lζ Bζ hL hLζ hLL hBB hζL hζB (hPf0 i) _
        ((hbS i).mul huS (hbBS i) huBS) ((hbBS i).mul huBS)
    have t5 : ∀ i j, ParHolderOn α A (fun X ↦
        Pf i X.1 * ζ X.2 * (a X i j * Du j X) + Pf j X.1 * ζ X.2 * (a X i j * Du i X)) ∧
        BddOn A (fun X ↦
        Pf i X.1 * ζ X.2 * (a X i j * Du j X) + Pf j X.1 * ζ X.2 * (a X i j * Du i X)) :=
      fun i j ↦ by
        obtain ⟨L, B, hL, hLL, hBB⟩ := hP i
        obtain ⟨L', B', hL', hLL', hBB'⟩ := hP j
        have s1 := hcut (Pf i) ζ L B Lζ Bζ hL hLζ hLL hBB hζL hζB (hPf0 i) _
          ((haS i j).mul (hDuH j) (haBS i j) (hDuB j)) ((haBS i j).mul (hDuB j))
        have s2 := hcut (Pf j) ζ L' B' Lζ Bζ hL' hLζ hLL' hBB' hζL hζB (hPf0 j) _
          ((haS i j).mul (hDuH i) (haBS i j) (hDuB i)) ((haBS i j).mul (hDuB i))
        exact ⟨s1.1.add s2.1, s1.2.add s2.2⟩
    refine ⟨(((t1.1.add t2.1).sub
      (ParHolderOn.sum _ fun i _ ↦ ParHolderOn.sum _ fun j _ ↦ (t3 i j).1)).sub
      (ParHolderOn.sum _ fun i _ ↦ (t4 i).1)).sub
      (ParHolderOn.sum _ fun i _ ↦ ParHolderOn.sum _ fun j _ ↦ (t5 i j).1), ?_⟩
    exact (((t1.2.add t2.2).sub
      (BddOn.sum _ fun i _ ↦ BddOn.sum _ fun j _ ↦ (t3 i j).2)).sub
      (BddOn.sum _ fun i _ ↦ (t4 i).2)).sub
      (BddOn.sum _ fun i _ ↦ BddOn.sum _ fun j _ ↦ (t5 i j).2)
  -- the extended coefficients
  obtain ⟨hθH, hθBd⟩ := parHolderOn_mul_cutoff hαr hα1r hLθ le_rfl hθL hθB h1L h1B A
  have hcutK : ∀ F : E × ℝ → ℝ, ParHolderOn α K F → BddOn K F →
      ParHolderOn α A (fun X ↦ θ X.1 * F X) ∧ BddOn A (fun X ↦ θ X.1 * F X) := by
    intro F hF hFB
    have hvan : ∀ X ∈ A, X ∉ K → θ X.1 * (fun _ : ℝ ↦ (1 : ℝ)) X.2 = 0 := fun X hX hXK ↦ by
      have hd : 3 * r < dist X.1 x₀ := by
        by_contra hle
        exact hXK (hAK X hX (not_lt.1 hle))
      simp [hθ0 X.1 hd.le]
    have h1 := ParHolderOn.cutoff_mul hθH hθBd hvan hF hFB
    refine ⟨by simpa only [mul_one] using h1, ?_⟩
    obtain ⟨M, hM⟩ := hFB
    refine ⟨|Bθ| * |M|, fun X hX ↦ ?_⟩
    beta_reduce
    by_cases hXK : X ∈ K
    · rw [abs_mul]
      exact mul_le_mul ((hθB _).trans (le_abs_self _)) ((hM X hXK).trans (le_abs_self _))
        (abs_nonneg _) (abs_nonneg _)
    · have := hvan X hX hXK
      simp only [mul_one] at this
      rw [this, zero_mul, abs_zero]
      positivity
  set at' : Fin N → Fin N → E × ℝ → ℝ :=
    fun i j X ↦ θ X.1 * a X i j + (1 - θ X.1) * (if i = j then 1 else 0) with hat'
  have hat'H : ∀ i j, ParHolderOn α A (at' i j) ∧ BddOn A (at' i j) := by
    intro i j
    obtain ⟨h1, h2⟩ := hcutK _ (ha i j) (haB i j)
    have h3 : ParHolderOn α A fun X ↦ (1 - θ X.1 * (fun _ : ℝ ↦ (1 : ℝ)) X.2) *
        (if i = j then (1 : ℝ) else 0) :=
      ((ParHolderOn.const _ _ 1).sub hθH).mul (ParHolderOn.const _ _ _)
        ((BddOn.const _ 1).sub hθBd) (BddOn.const _ _)
    have h4 : BddOn A fun X ↦ (1 - θ X.1 * (fun _ : ℝ ↦ (1 : ℝ)) X.2) *
        (if i = j then (1 : ℝ) else 0) :=
      ((BddOn.const _ 1).sub hθBd).mul (BddOn.const _ _)
    simp only [mul_one] at h3 h4
    exact ⟨h1.add h3, h2.add h4⟩
  have hbt : ∀ i, ParHolderOn α A (fun X ↦ θ X.1 * b X i) ∧ BddOn A (fun X ↦ θ X.1 * b X i) :=
    fun i ↦ hcutK _ (hb i) (hbB i)
  have hct := hcutK c hc hcB
  let aT : Fin N → Fin N → HolderSpace α (@slab (EuclideanSpace ℝ (Fin N)) 0 T) ℝ :=
    fun i j ↦ holderSpaceOf t₁ (at' i j) hα₀ (hat'H i j).1 (hat'H i j).2
  let bT : Fin N → HolderSpace α (@slab (EuclideanSpace ℝ (Fin N)) 0 T) ℝ :=
    fun i ↦ holderSpaceOf t₁ (fun X ↦ θ X.1 * b X i) hα₀ (hbt i).1 (hbt i).2
  let cT : HolderSpace α (@slab (EuclideanSpace ℝ (Fin N)) 0 T) ℝ :=
    holderSpaceOf t₁ (fun X ↦ θ X.1 * c X) hα₀ hct.1 hct.2
  let gT : HolderSpace α (@slab (EuclideanSpace ℝ (Fin N)) 0 T) ℝ :=
    holderSpaceOf t₁ g hα₀ hgHB.1 hgHB.2
  -- ellipticity of the extended matrix
  have hellT : ∃ lamT : ℝ, 0 < lamT ∧ ∀ (p : @slab (EuclideanSpace ℝ (Fin N)) 0 T) (ξ : E),
      lamT * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ aT i j p).toQuadraticForm' ξ := by
    refine ⟨min lam 1, lt_min hlam one_pos, fun p ξ ↦ ?_⟩
    rw [quadForm_eq_sum]
    simp only [Matrix.of_apply, aT, holderSpaceOf_apply']
    set X : E × ℝ := ((p : ParabolicSpaceTime E).space, (p : ParabolicSpaceTime E).time + t₁)
      with hXdef
    have hXA : X ∈ A := ⟨mem_univ _, by linarith [(mem_slab.1 p.2).1],
      by linarith [(mem_slab.1 p.2).2]⟩
    have hsplit : ∑ i, ∑ j, at' i j X * ξ i * ξ j =
        θ X.1 * ∑ i, ∑ j, a X i j * ξ i * ξ j + (1 - θ X.1) * ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [hat', add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji]) (by simp)]
        simp only [ite_true]
        ring
    rw [hsplit]
    obtain ⟨hθ0', hθ1'⟩ := hθI X.1
    have hξ := sq_nonneg ‖ξ‖
    have hm1 := min_le_right lam 1
    have hml := min_le_left lam 1
    rcases hθ0'.eq_or_lt with h0 | hpos
    · rw [← h0]
      nlinarith
    · have hXK : X ∈ K := hAK X hXA (by
        by_contra hgt
        exact absurd (hθ0 X.1 (not_le.1 hgt).le) hpos.ne')
      have hQ := hell' X hXK ξ
      have e1 := mul_le_mul_of_nonneg_left hQ hθ0'
      have e2 := mul_le_mul_of_nonneg_right hml hξ
      have e3 := mul_le_mul_of_nonneg_right hm1 hξ
      have e4 := mul_le_mul_of_nonneg_left e2 hθ0'
      have e5 := mul_le_mul_of_nonneg_left e3 (sub_nonneg.2 hθ1')
      nlinarith
  -- the localized function and the hypotheses of the identification theorem
  set W : E × ℝ → ℝ := fun Y ↦ ψ Y.1 * ζ (Y.2 + t₁) * u (Y.1, Y.2 + t₁) with hW
  have hopen : IsOpen {y : E | 3 * r / 2 < dist y x₀} :=
    isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hfar : ∀ x : E, ¬ dist x x₀ < 2 * r → ∀ᶠ y in 𝓝 x, ψ y = 0 := fun x hd ↦ by
    filter_upwards [hopen.mem_nhds (show 3 * r / 2 < dist x x₀ by
      linarith [not_lt.1 hd])] with y hy
    exact hψ0' y hy
  have hnearU : ∀ x t, t ∈ Icc t₁ (t₁ + T) → dist x x₀ < 2 * r → (x, t) ∈ U :=
    fun x t ht hd ↦ hK (hAK (x, t) ⟨mem_univ _, ht⟩ (by simp only; linarith))
  have hψd : ∀ x, DifferentiableAt ℝ ψ x := fun x ↦ (hψ3.differentiable (by simp)) x
  have hζd : ∀ t, DifferentiableAt ℝ ζ t := fun t ↦ (hζ2.differentiable (by simp)) t
  have hcont : ContinuousOn W (univ ×ˢ Icc 0 (T : ℝ)) := by
    intro Y hY
    have hYt : Y.2 + t₁ ∈ Icc t₁ (t₁ + T) := ⟨by linarith [hY.2.1], by linarith [hY.2.2]⟩
    refine ContinuousAt.continuousWithinAt ?_
    by_cases hd : dist Y.1 x₀ < 2 * r
    · have hXU := hnearU Y.1 _ hYt hd
      have huc : ContinuousAt u (Y.1, Y.2 + t₁) :=
        hu.2.1.continuousOn.continuousAt (hu.1.mem_nhds hXU)
      have hsh : ContinuousAt (fun Z : E × ℝ ↦ (Z.1, Z.2 + t₁)) Y := by fun_prop
      exact ((η.continuous.comp continuous_fst).continuousAt.mul
        ((ζb.continuous.comp (continuous_snd.add continuous_const)).continuousAt)).mul
        (ContinuousAt.comp (f := fun Z : E × ℝ ↦ (Z.1, Z.2 + t₁)) (x := Y) huc hsh)
    · have hev : W =ᶠ[𝓝 Y] fun _ ↦ 0 := by
        have hY' : ∀ᶠ Z in 𝓝 Y, 3 * r / 2 < dist Z.1 x₀ :=
          continuous_fst.continuousAt.preimage_mem_nhds (hopen.mem_nhds (show
            3 * r / 2 < dist Y.1 x₀ by linarith [not_lt.1 hd]))
        filter_upwards [hY'] with Z hZ
        simp [hW, hψ0' Z.1 hZ]
      exact continuousAt_const.congr hev.symm
  have hbdd : ∃ M : ℝ, ∀ x, ∀ t ∈ Icc 0 (T : ℝ), |W (x, t)| ≤ M := by
    refine ⟨M₀, fun x t ht ↦ ?_⟩
    have hXA : (x, t + t₁) ∈ A := ⟨mem_univ _, by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hd : dist x x₀ ≤ 3 * r
    · have hXK := hAK _ hXA hd
      have h1 := h₀ _ hXK
      simp only [hW, abs_mul]
      obtain ⟨a0, a1⟩ := hψI x
      obtain ⟨b0, b1⟩ := hζI (t + t₁)
      rw [abs_of_nonneg a0, abs_of_nonneg b0]
      calc ψ x * ζ (t + t₁) * |u (x, t + t₁)| ≤ 1 * 1 * M₀ :=
            mul_le_mul (mul_le_mul a1 b1 b0 zero_le_one) h1 (abs_nonneg _) (by norm_num)
        _ = M₀ := by ring
    · have h0 : ψ x = 0 := hψ0' x (by linarith [not_le.1 hd])
      simp only [hW, h0, zero_mul, abs_zero]
      exact hM₀
  have hcd : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, ContDiffAt ℝ 2 (fun y ↦ W (y, t)) x := by
    intro t ht x
    have htI : t + t₁ ∈ Icc t₁ (t₁ + T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hd : dist x x₀ < 2 * r
    · exact contDiffAt_cutoff_mul (X := (x, t + t₁)) hu (hnearU x _ htI hd)
        (hψ3.of_le (by norm_num))
    · refine contDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [hfar x hd] with y hy
      simp [hW, hy]
  have hdt : ∀ t ∈ Ioo 0 (T : ℝ), ∀ x, DifferentiableAt ℝ (fun s ↦ W (x, s)) t := by
    intro t ht x
    have htI : t + t₁ ∈ Icc t₁ (t₁ + T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    by_cases hd : dist x x₀ < 2 * r
    · have h1 := (deriv_cutoff_mul (ψ := ψ) (X := (x, t + t₁)) hu (hnearU x _ htI hd)
        (hζd _)).1
      exact h1.comp t (differentiableAt_id.add_const t₁)
    · have h0 : ψ x = 0 := hψ0' x (by linarith [not_lt.1 hd])
      have : (fun s ↦ W (x, s)) = fun _ ↦ 0 := funext fun s ↦ by simp [hW, h0]
      rw [this]
      exact differentiableAt_const _
  have hinit : ∀ x, W (x, 0) = 0 := fun x ↦ by simp [hW, hζt₁]
  have heqW : ∀ t (ht : t ∈ Ioo 0 (T : ℝ)) x, deriv (fun s ↦ W (x, s)) t =
      ∑ i, ∑ j, aT i j (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fderiv ℝ fun y ↦ W (y, t)) x (𝐞 i) (𝐞 j) +
        ∑ i, bT i (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) *
          fderiv ℝ (fun y ↦ W (y, t)) x (𝐞 i) +
        cT (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) * W (x, t) +
        gT (slabMk x ⟨t, Ioo_subset_Icc_self ht⟩) := by
    intro t ht x
    simp only [aT, bT, cT, gT, holderSpaceOf_apply]
    have htI : t + t₁ ∈ Icc t₁ (t₁ + T) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hdW : deriv (fun s ↦ W (x, s)) t = deriv (fun s ↦ ψ x * ζ s * u (x, s)) (t + t₁) :=
      deriv_comp_add_const (f := fun s ↦ ψ x * ζ s * u (x, s)) (a := t₁) (x := t)
    rw [hdW]
    by_cases hd : dist x x₀ < 2 * r
    · have hXU := hnearU x _ htI hd
      have hθx : θ x = 1 := hθ1 x (mem_closedBall.2 hd.le)
      have e0 := (deriv_cutoff_mul (ψ := ψ) (X := (x, t + t₁)) hu hXU (hζd _)).2
      have e1 : ∀ v, fderiv ℝ (fun y ↦ W (y, t)) x v =
          ζ (t + t₁) * (fderiv ℝ ψ x v * u (x, t + t₁) +
            ψ x * fderiv ℝ (fun y ↦ u (y, t + t₁)) x v) := fun v ↦
        fderiv_cutoff_mul_apply (ζ := ζ) (X := (x, t + t₁)) hu hXU (hψd x) v
      have e2 : ∀ v v', fderiv ℝ (fderiv ℝ fun y ↦ W (y, t)) x v v' =
          ζ (t + t₁) * (ψ x * fderiv ℝ (fderiv ℝ fun y ↦ u (y, t + t₁)) x v v' +
            fderiv ℝ ψ x v * fderiv ℝ (fun y ↦ u (y, t + t₁)) x v' +
            fderiv ℝ ψ x v' * fderiv ℝ (fun y ↦ u (y, t + t₁)) x v +
            u (x, t + t₁) * fderiv ℝ (fderiv ℝ ψ) x v v') := fun v v' ↦
        fderiv_fderiv_cutoff_mul_apply (ζ := ζ) (X := (x, t + t₁)) hu hXU
          (hψ3.of_le (by norm_num)) v v'
      have key := near_identity (ψ x) (ζ (t + t₁)) (deriv ζ (t + t₁)) (u (x, t + t₁))
        (deriv (fun s ↦ u (x, s)) (t + t₁)) (f (x, t + t₁)) (c (x, t + t₁))
        (fun i ↦ Pf i x) (fun i ↦ b (x, t + t₁) i) (fun i ↦ Du i (x, t + t₁))
        (fun i j ↦ Qf i j x) (fun i j ↦ a (x, t + t₁) i j)
        (fun i j ↦ fderiv ℝ (fderiv ℝ fun y ↦ u (y, t + t₁)) x (𝐞 i) (𝐞 j))
        (heq (x, t + t₁) hXU)
      rw [e0]
      simp only [e1, e2]
      simp only [hat', hθx, hg, hW, hPf, hQf, hDu, one_mul, sub_self, zero_mul,
        add_zero] at key ⊢
      linarith [key]
    · have h0 : ψ x = 0 := hψ0' x (by linarith [not_lt.1 hd])
      have hd' : 3 * r / 2 < dist x x₀ := by linarith [not_lt.1 hd]
      have hev : (fun y ↦ W (y, t)) =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [hfar x hd] with y hy
        simp [hW, hy]
      have e1 : fderiv ℝ (fun y ↦ W (y, t)) x = 0 := by
        rw [hev.fderiv_eq]; simp
      have e2 : fderiv ℝ (fderiv ℝ fun y ↦ W (y, t)) x = 0 := by
        rw [hev.fderiv.fderiv_eq]; simp
      have e3 : (fun s ↦ ψ x * ζ s * u (x, s)) = fun _ ↦ 0 := funext fun s ↦ by simp [h0]
      rw [e1, e2, e3]
      simp [hg, hW, h0, hPf0 _ x hd', hQf0 _ _ x hd']
  obtain ⟨v, hv⟩ := exists_parabolicC2Holder_eq hα₀ hα₁ hT aT bT cT hellT gT hcont hbdd hcd hdt
    heqW hinit
  refine ⟨T, hT, hTr, v, fun x hx t ht τ hτ ↦ ?_⟩
  rw [hv x τ]
  have hτt : (τ : ℝ) + t₁ = t := by rw [hτ, ht₁]; ring
  simp only [hW, hτt]
  rw [hψ1 x (ball_subset_closedBall hx), hζ1 t (by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [ht.1, ht.2])]
  ring

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
