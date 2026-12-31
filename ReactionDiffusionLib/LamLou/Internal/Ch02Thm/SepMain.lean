/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.SepProd

/-!
# Separation argument, step 4 (internal, Theorem 2.2.13 (ii))

Lam–Lou, proof of Theorem 2.2.13 (pp. 49–50): with `φ(x, t) = k(t) φ(x, s₀)` (`phi_ratio_eq`),
the weak form of `φ_t − d Δφ − c φ = l φ` tested with `ζ(x) χ(t)` (`PerData.integral_tensor_eq`)
reads `−A(ζ) ∫ χ' k = ∫ χ k (B_t(ζ) − d G(ζ))` with `A(ζ) = ∫_Ω ζ φ(·, s₀)`,
`B_t(ζ) = ∫_Ω ζ (c(·, t) + l) φ(·, s₀)`, `G(ζ) = ∫_Ω ∇ζ · ∇φ(·, s₀)`. Combining two test
functions `ζ`, `ζ₀` with `A(ζ₀) ≠ 0` removes the left side:
`A(ζ₀) (B_t(ζ) − d G(ζ)) = A(ζ) (B_t(ζ₀) − d G(ζ₀))` for `t ∈ (0, 1)`. Taking the difference
at `t` and `s₀` gives `∫_Ω ζ ((c(·, t) − c(·, s₀)) A(ζ₀) − κ(t)) φ(·, s₀) = 0` for all `ζ`,
hence `c(x, t) − c(x, s₀)` does not depend on `x` (`sep_of_integral_eq_zero`).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal Distributions ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

variable {Ω : Set E} {O : Opens (E × ℝ)} {φ ψ : E × ℝ → ℝ} {Dφ Dψ : E × ℝ → E →L[ℝ] ℝ}
  {φxx ψxx : Fin N → Fin N → E × ℝ → ℝ} {φt ψt : E × ℝ → ℝ}

/-- A function continuous on `Ω̄ × [0, 1]` is integrable on each time slice. -/
theorem integrableOn_slice (hΩb : Bornology.IsBounded Ω) {g : E × ℝ → ℝ}
    (hg : ContinuousOn g (closure Ω ×ˢ Icc 0 1)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IntegrableOn (fun x => g (x, t)) Ω :=
  ((hg.comp (continuousOn_id.prodMk continuousOn_const) fun _ hx =>
    ⟨hx, ht⟩).integrableOn_compact hΩb.isCompact_closure).mono_set subset_closure

/-- A function continuous on `[0, 1]` times a test function is integrable on `(0, 1)`. -/
theorem integrableOn_test_mul {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 1)) (χ : ℝ → ℝ)
    (hχ : Continuous χ) : IntegrableOn (fun t => χ t * g t) (Ioo 0 1) :=
  ((hχ.continuousOn.mul hg).integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self

/-- **The separation argument**: if `∫∫ φ ψ |∇ log(ψ/φ)|² = 0` for an eigenfunction `φ` and an
adjoint eigenfunction `ψ`, then `c(x, t) − c(y, t) = c(x, 1/2) − c(y, 1/2)` for `t ∈ (0, 1)`. -/
theorem sep_of_integral_eq_zero (hΩ : IsSmoothConnectedDomain Ω) (hφ : PerData Ω O φ Dφ φxx φt)
    (hψ : PerData Ω O ψ Dψ ψxx ψt) (hφpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < φ X)
    (hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d l : ℝ}
    (hφeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      φt X - ∑ i, d * φxx i i X - c X * φ X = l * φ X)
    (hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = l * ψ X)
    (hS : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 = 0) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      c (x, t) - c (y, t) = c (x, 1 / 2) - c (y, 1 / 2) := by
  have hΩo := hφ.isOpen
  have hΩb := hφ.bdd
  have hD := dwlogq_eq_zero hφ hψ hφpos hψpos hS
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  set s₀ : ℝ := 1 / 2 with hs₀
  have hs₀I : s₀ ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hr := phi_ratio_eq hΩ hφ hψ hφpos hψpos hD hφeq hψeq hx₀
  have hc' : ∀ y ∈ Ω, ∀ r ∈ Ioo (0 : ℝ) 1, (y, r) ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 :=
    fun y hy r hr => ⟨subset_closure hy, Ioo_subset_Icc_self hr⟩
  have hθ : 0 < φ (x₀, s₀) := hφpos _ (hc' x₀ hx₀ s₀ hs₀I)
  obtain ⟨k, hk⟩ : ∃ k : ℝ → ℝ, k = fun t => φ (x₀, t) / φ (x₀, s₀) := ⟨_, rfl⟩
  have hkpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < k t := fun t ht => by
    rw [hk]; exact div_pos (hφpos _ (hc' x₀ hx₀ t ht)) hθ
  have hφk : ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, φ (x, t) = k t * φ (x, s₀) := by
    intro x hx t ht
    have := hr x hx t ht s₀ hs₀I
    rw [hk]
    field_simp
    linarith
  have hDk : ∀ x ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1, Dφ (x, t) = k t • Dφ (x, s₀) := by
    intro x hx t ht
    have h1 := hφ.hasFDeriv (x, t) ⟨hx, Ioo_subset_Icc_self ht⟩
    have h2 := (hφ.hasFDeriv (x, s₀) ⟨hx, Ioo_subset_Icc_self hs₀I⟩).const_mul (k t)
    have h3 : (fun y => φ (y, t)) =ᶠ[𝓝 x] fun y => k t * φ (y, s₀) := by
      filter_upwards [hΩo.mem_nhds hx] with y hy
      exact hφk y hy t ht
    exact h1.unique (h2.congr_of_eventuallyEq h3)
  -- the spatial functionals
  obtain ⟨A, hA⟩ : ∃ A : 𝓓(⟨Ω, hΩo⟩, ℝ) → ℝ,
      A = fun (ζ : 𝓓(⟨Ω, hΩo⟩, ℝ)) => ∫ x in Ω, ζ x * φ (x, s₀) :=
    ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ → 𝓓(⟨Ω, hΩo⟩, ℝ) → ℝ,
      B = fun t (ζ : 𝓓(⟨Ω, hΩo⟩, ℝ)) => ∫ x in Ω, ζ x * ((c (x, t) + l) * φ (x, s₀)) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : 𝓓(⟨Ω, hΩo⟩, ℝ) → ℝ, G = fun (ζ : 𝓓(⟨Ω, hΩo⟩, ℝ)) =>
      ∫ x in Ω, ∑ i,
      fderiv ℝ (ζ : E → ℝ) x (EuclideanSpace.single i 1) *
        Dφ (x, s₀) (EuclideanSpace.single i 1) := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : 𝓓(⟨Ω, hΩo⟩, ℝ) → ℝ → ℝ, R = fun (ζ : 𝓓(⟨Ω, hΩo⟩, ℝ)) t =>
      (∫ x in Ω, ζ x * ((c (x, t) + l) * φ (x, t))) - d * ∫ x in Ω, ∑ i,
        fderiv ℝ (ζ : E → ℝ) x (EuclideanSpace.single i 1) *
          Dφ (x, t) (EuclideanSpace.single i 1) := ⟨_, rfl⟩
  have hRk : ∀ ζ, ∀ t ∈ Ioo (0 : ℝ) 1, R ζ t = k t * (B t ζ - d * G ζ) := by
    intro ζ t ht
    have e1 : ∫ x in Ω, ζ x * ((c (x, t) + l) * φ (x, t)) = k t * B t ζ := by
      simp only [hB]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
      rw [hφk x hx t ht]
      ring
    have e2 : ∫ x in Ω, ∑ i, fderiv ℝ (ζ : E → ℝ) x (EuclideanSpace.single i 1) *
        Dφ (x, t) (EuclideanSpace.single i 1) = k t * G ζ := by
      simp only [hG]
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
      rw [hDk x hx t ht, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [smul_apply, smul_eq_mul]
      ring
    simp only [hR]
    rw [e1, e2]
    ring
  have hmk : ∀ ζ : 𝓓(⟨Ω, hΩo⟩, ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      ∫ x in Ω, ζ x * φ (x, t) = k t * A ζ := by
    intro ζ t ht
    simp only [hA]
    rw [← integral_const_mul]
    refine setIntegral_congr_fun hΩo.measurableSet fun x hx => ?_
    rw [hφk x hx t ht]
    ring
  -- continuity of `R ζ` on `[0, 1]`
  have hRc : ∀ ζ : 𝓓(⟨Ω, hΩo⟩, ℝ), ContinuousOn (R ζ) (Icc 0 1) := by
    intro ζ
    have hζc : Continuous (ζ : E → ℝ) := ζ.continuous
    have hDζ : Continuous (fderiv ℝ (ζ : E → ℝ)) := ζ.contDiff.continuous_fderiv (by simp)
    rw [hR]
    refine (continuousOn_spaceInt hΩo hΩb ((hζc.comp continuous_fst).continuousOn.mul
      ((hc.add continuousOn_const).mul hφ.cont))).sub
      (continuousOn_const.mul (continuousOn_spaceInt hΩo hΩb (f := fun X => ∑ i,
        fderiv ℝ (ζ : E → ℝ) X.1 (EuclideanSpace.single i 1) *
          Dφ X (EuclideanSpace.single i 1)) ?_))
    exact continuousOn_finsetSum _ fun i _ =>
      ((hDζ.comp continuous_fst).continuousOn.clm_apply continuousOn_const).mul (hφ.contDi i)
  -- a test function `ζ₀` with `A ζ₀ ≠ 0`
  obtain ⟨ζ₀, hA₀⟩ : ∃ ζ₀ : 𝓓(⟨Ω, hΩo⟩, ℝ), A ζ₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    simp only [hA] at hcon
    have h0 := eq_zero_of_forall_test hΩo (g := fun x => φ (x, s₀))
      (hφ.cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
        ⟨subset_closure hx, Ioo_subset_Icc_self hs₀I⟩) hcon x₀ hx₀
    exact hθ.ne' h0
  -- the combined identity
  have key : ∀ ζ : 𝓓(⟨Ω, hΩo⟩, ℝ), ∀ t ∈ Ioo (0 : ℝ) 1,
      A ζ₀ * (B t ζ - d * G ζ) = A ζ * (B t ζ₀ - d * G ζ₀) := by
    intro ζ
    have hg := eq_zero_of_forall_test_Ioo (g := fun t => A ζ₀ * R ζ t - A ζ * R ζ₀ t)
      ((continuousOn_const.mul (hRc ζ)).sub (continuousOn_const.mul (hRc ζ₀)) |>.mono
        Ioo_subset_Icc_self) fun χ => by
      have hχc : Continuous (χ : ℝ → ℝ) := χ.continuous
      have w1 := PerData.integral_tensor_eq hΩ hφ hc hφeq ζ χ
      have w2 := PerData.integral_tensor_eq hΩ hφ hc hφeq ζ₀ χ
      have m1 : ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * ∫ x in Ω, ζ x * φ (x, t) =
          A ζ * ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * k t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [hmk ζ t ht]
        ring
      have m2 : ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * ∫ x in Ω, ζ₀ x * φ (x, t) =
          A ζ₀ * ∫ t in Ioo (0 : ℝ) 1, deriv (χ : ℝ → ℝ) t * k t := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        rw [hmk ζ₀ t ht]
        ring
      rw [m1] at w1
      rw [m2] at w2
      have I1 := (integrableOn_test_mul (hRc ζ) _ hχc).const_mul (A ζ₀)
      have I2 := (integrableOn_test_mul (hRc ζ₀) _ hχc).const_mul (A ζ)
      have e : ∫ t in Ioo (0 : ℝ) 1, χ t * (A ζ₀ * R ζ t - A ζ * R ζ₀ t) =
          ∫ t in Ioo (0 : ℝ) 1, (A ζ₀ * (χ t * R ζ t) - A ζ * (χ t * R ζ₀ t)) :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
      rw [e, integral_sub I1 I2, integral_const_mul, integral_const_mul]
      simp only [hR] at w1 w2 ⊢
      linear_combination A ζ₀ * w1 - A ζ * w2
    intro t ht
    have h1 := hg t ht
    rw [hRk ζ t ht, hRk ζ₀ t ht] at h1
    have hkt := (hkpos t ht).ne'
    have h2 : k t * (A ζ₀ * (B t ζ - d * G ζ) - A ζ * (B t ζ₀ - d * G ζ₀)) = 0 := by
      linear_combination h1
    rcases mul_eq_zero.1 h2 with h | h
    · exact absurd h hkt
    · linarith
  -- `c(x, t) − c(x, s₀)` does not depend on `x`
  have hcx : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x ∈ Ω,
      (c (x, t) - c (x, s₀)) * A ζ₀ - (B t ζ₀ - B s₀ ζ₀) = 0 := by
    intro t ht
    have hgc : ContinuousOn (fun x => ((c (x, t) - c (x, s₀)) * A ζ₀ - (B t ζ₀ - B s₀ ζ₀)) *
        φ (x, s₀)) Ω := by
      have hsl : ∀ r ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x => c (x, r)) Ω := fun r hr =>
        hc.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨subset_closure hx, hr⟩
      exact ((((hsl t (Ioo_subset_Icc_self ht)).sub (hsl s₀ (Ioo_subset_Icc_self hs₀I))).mul
        continuousOn_const).sub continuousOn_const).mul
        (hφ.cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx =>
          ⟨subset_closure hx, Ioo_subset_Icc_self hs₀I⟩)
    have h0 := eq_zero_of_forall_test hΩo hgc fun ζ => by
      have k1 := key ζ t ht
      have k2 := key ζ s₀ hs₀I
      have hζc : Continuous (ζ : E → ℝ) := ζ.continuous
      have hint : ∀ r ∈ Icc (0 : ℝ) 1,
          IntegrableOn (fun x => ζ x * ((c (x, r) + l) * φ (x, s₀))) Ω := fun r hr =>
        integrableOn_slice hΩb (g := fun X => ζ X.1 * ((c X + l) * φ (X.1, s₀)))
          ((hζc.comp continuous_fst).continuousOn.mul ((hc.add continuousOn_const).mul
            (hφ.cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun X hX =>
              ⟨hX.1, Ioo_subset_Icc_self hs₀I⟩))) hr
      have hA' : IntegrableOn (fun x => ζ x * φ (x, s₀)) Ω :=
        integrableOn_slice hΩb (g := fun X => ζ X.1 * φ (X.1, s₀))
          ((hζc.comp continuous_fst).continuousOn.mul
            (hφ.cont.comp (continuous_fst.prodMk continuous_const).continuousOn fun X hX =>
              ⟨hX.1, Ioo_subset_Icc_self hs₀I⟩)) (Ioo_subset_Icc_self hs₀I)
      have f1 : ∫ x in Ω, ζ x * ((c (x, t) - c (x, s₀)) * φ (x, s₀)) = B t ζ - B s₀ ζ := by
        simp only [hB]
        rw [← integral_sub (hint t (Ioo_subset_Icc_self ht)) (hint s₀ (Ioo_subset_Icc_self hs₀I))]
        exact setIntegral_congr_fun hΩo.measurableSet fun x _ => by ring
      have f2 : IntegrableOn (fun x => ζ x * ((c (x, t) - c (x, s₀)) * φ (x, s₀))) Ω :=
        ((hint t (Ioo_subset_Icc_self ht)).sub (hint s₀ (Ioo_subset_Icc_self hs₀I))).congr_fun
          (fun x _ => by simp only [Pi.sub_apply]; ring) hΩo.measurableSet
      have e1 : ∫ x in Ω, ζ x * (((c (x, t) - c (x, s₀)) * A ζ₀ - (B t ζ₀ - B s₀ ζ₀)) *
          φ (x, s₀)) = A ζ₀ * (B t ζ - B s₀ ζ) - (B t ζ₀ - B s₀ ζ₀) * A ζ := by
        rw [← f1, ← integral_const_mul, hA, ← integral_const_mul,
          ← integral_sub (f2.const_mul _) (hA'.const_mul _)]
        exact setIntegral_congr_fun hΩo.measurableSet fun x _ => by ring
      rw [e1]
      linear_combination k1 - k2
    intro x hx
    have h1 := h0 x hx
    rcases mul_eq_zero.1 h1 with h | h
    · exact h
    · exact absurd h (hφpos _ (hc' x hx s₀ hs₀I)).ne'
  intro x hx y hy t ht
  have e1 := hcx t ht x hx
  have e2 := hcx t ht y hy
  have h3 : (c (x, t) - c (y, t) - (c (x, s₀) - c (y, s₀))) * A ζ₀ = 0 := by
    linear_combination e1 - e2
  rcases mul_eq_zero.1 h3 with h | h
  · linarith
  · exact absurd h hA₀

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm

end
