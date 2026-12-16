/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.ChartPullback.Problem
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Statement
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm630.Entries
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompContinuousLinearEquiv
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Lemma 6.29 in shifted zeroth-coordinate form

Gilbarg–Trudinger Lemma 6.29 is stated with the normal coordinate `x (Fin.last m)` and the flat
boundary portion on `{x (Fin.last m) = 0}`. PaperLib's boundary charts use the zeroth
coordinate. Let `P = swapZeroLast m` (exchange of the coordinates `0` and `Fin.last m`) and
`τ z = P z + v`. Applying Lemma 6.29 to `u ∘ τ` on `τ⁻¹ Ω`, we obtain (`lemma629_shift`) the
weighted estimate (6.73) for a domain `Ω ⊆ {x₀ > v₀}` with a flat boundary portion
`shiftFlat m v '' T` on `{x₀ = v₀}`, where `shiftFlat m v x' = P (x', 0) + v`, and normal
obliqueness `κ ≤ |β₀|`. The conclusion is stated with operator norms.

With `v = 0` this is the half-space convention of PaperLib (`HalfSpace m = {y₀ > 0}`); with
`T = ∅` and `v` far away it is the interior estimate (GT Theorem 6.2 with `|u|₀` on the right)
for an arbitrary bounded open set.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm630

open Set Metric TauCeti.PDE
open scoped NNReal

variable {m : ℕ}

local notation "Eₘ" => EuclideanSpace ℝ (Fin (m + 1))

/-- The shifted flat embedding `x' ↦ P (x', 0) + v`, with `P = swapZeroLast m`. -/
@[expose] def shiftFlat (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1)))
    (x' : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin (m + 1)) :=
  swapZeroLast m (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) + v

/-- The distance to the boundary away from the flat portion. -/
@[expose] def flatDist (Ω : Set (EuclideanSpace ℝ (Fin (m + 1))))
    (T : Set (EuclideanSpace ℝ (Fin m))) (v x : EuclideanSpace ℝ (Fin (m + 1))) : ℝ :=
  infDist x (frontier Ω \ shiftFlat m v '' T)

theorem swapZeroLast_apply' (w : Eₘ) (i : Fin (m + 1)) :
    swapZeroLast m w i = w (Equiv.swap 0 (Fin.last m) i) := by
  simp [swapZeroLast, LinearIsometryEquiv.piLpCongrLeft_apply]

@[simp]
theorem swapZeroLast_swapZeroLast' (w : Eₘ) : swapZeroLast m (swapZeroLast m w) = w := by
  ext i
  simp [swapZeroLast_apply']

theorem swapZeroLast_single (i : Fin (m + 1)) :
    swapZeroLast m (EuclideanSpace.single i 1) =
      EuclideanSpace.single (Equiv.swap 0 (Fin.last m) i) (1 : ℝ) := by
  ext k
  simp [swapZeroLast_apply', Equiv.swap_apply_eq_iff]

/-- The affine isometry `τ z = P z + v`. -/
@[expose] def shiftSwap (m : ℕ) (v : EuclideanSpace ℝ (Fin (m + 1))) :
    EuclideanSpace ℝ (Fin (m + 1)) ≃ᵢ EuclideanSpace ℝ (Fin (m + 1)) :=
  (swapZeroLast m).toIsometryEquiv.trans (IsometryEquiv.addRight v)

theorem shiftSwap_apply (v z : Eₘ) : shiftSwap m v z = swapZeroLast m z + v := rfl

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  (w₀ : EuclideanSpace ℝ (Fin (m + 1)))

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
private lemma comp_shiftSwap_eq (g : Eₘ → F) :
    (fun z ↦ g (shiftSwap m w₀ z)) =
      (fun w ↦ g (w + w₀)) ∘ (swapZeroLast m).toContinuousLinearEquiv := rfl

private lemma fderiv_comp_shiftSwap (g : Eₘ → F) (z : Eₘ) :
    fderiv ℝ (fun z ↦ g (shiftSwap m w₀ z)) z =
      (fderiv ℝ g (shiftSwap m w₀ z)).comp (swapZeroLast m : Eₘ →L[ℝ] Eₘ) := by
  rw [comp_shiftSwap_eq, ContinuousLinearEquiv.comp_right_fderiv, fderiv_comp_add_right]
  rfl

private lemma iteratedFDeriv_comp_shiftSwap (g : Eₘ → F) (z : Eₘ) :
    iteratedFDeriv ℝ 2 (fun z ↦ g (shiftSwap m w₀ z)) z =
      (iteratedFDeriv ℝ 2 g (shiftSwap m w₀ z)).compContinuousLinearMap
        fun _ ↦ (swapZeroLast m : Eₘ →L[ℝ] Eₘ) := by
  rw [comp_shiftSwap_eq, ContinuousLinearEquiv.iteratedFDeriv_comp_right,
    iteratedFDeriv_comp_add_right]
  rfl

private lemma iteratedFDeriv_comp_shiftSwap_single (g : Eₘ → ℝ) (z : Eₘ) (i j : Fin (m + 1)) :
    iteratedFDeriv ℝ 2 (fun z ↦ g (shiftSwap m w₀ z)) z
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      iteratedFDeriv ℝ 2 g (shiftSwap m w₀ z)
        ![EuclideanSpace.single (Equiv.swap 0 (Fin.last m) i) 1,
          EuclideanSpace.single (Equiv.swap 0 (Fin.last m) j) 1] := by
  rw [iteratedFDeriv_comp_shiftSwap, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  ext k : 1
  fin_cases k <;> simp [swapZeroLast_single]

private lemma fderiv_fderiv_comp_shiftSwap (g : Eₘ → ℝ) (z a b : Eₘ) :
    fderiv ℝ (fderiv ℝ (fun z ↦ g (shiftSwap m w₀ z))) z a b =
      fderiv ℝ (fderiv ℝ g) (shiftSwap m w₀ z) (swapZeroLast m a) (swapZeroLast m b) := by
  rw [comp_shiftSwap_eq, ContinuousLinearEquiv.fderiv_fderiv_comp_right_apply_apply,
    TauCeti.fderiv_fderiv_comp_add_right]
  rfl

private lemma nonDivergenceOp_comp_shiftSwap
    (a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (b : Eₘ → Eₘ) (c u : Eₘ → ℝ) (z : Eₘ) :
    nonDivergenceOp
        (fun z ↦ Matrix.of fun i j ↦
          a (shiftSwap m w₀ z) (Equiv.swap 0 (Fin.last m) i) (Equiv.swap 0 (Fin.last m) j))
        (fun z ↦ swapZeroLast m (b (shiftSwap m w₀ z))) (fun z ↦ c (shiftSwap m w₀ z))
        (fun z ↦ u (shiftSwap m w₀ z)) z =
      nonDivergenceOp a b c u (shiftSwap m w₀ z) := by
  simp only [nonDivergenceOp_apply, Matrix.of_apply, fderiv_fderiv_comp_shiftSwap,
    fderiv_comp_shiftSwap, ContinuousLinearMap.comp_apply, swapZeroLast_single]
  have hb : ∀ w, ((swapZeroLast m : Eₘ →L[ℝ] Eₘ)) (swapZeroLast m w) = w :=
    swapZeroLast_swapZeroLast'
  rw [hb]
  congr 2
  exact Fintype.sum_equiv (Equiv.swap 0 (Fin.last m)) _ _ fun i ↦
    Fintype.sum_equiv (Equiv.swap 0 (Fin.last m)) _ _ fun j ↦ rfl

private lemma holderOnWith_comp_shiftSwap {X : Type*} [PseudoEMetricSpace X] {g : Eₘ → X}
    {s : Set Eₘ} {C r : ℝ≥0} (h : HolderOnWith C r g s) :
    HolderOnWith C r (fun z ↦ g (shiftSwap m w₀ z)) (shiftSwap m w₀ ⁻¹' s) :=
  fun x hx y hy ↦ by simpa only [(shiftSwap m w₀).edist_eq] using h _ hx _ hy

private lemma holderOnWith_iteratedFDeriv_comp_shiftSwap {g : Eₘ → ℝ} {s t : Set Eₘ}
    {C : ℝ≥0} {α : ℝ≥0} (hst : MapsTo (shiftSwap m w₀) s t)
    (h : HolderOnWith C α (iteratedFDeriv ℝ 2 g) t) :
    HolderOnWith C α (iteratedFDeriv ℝ 2 (fun z ↦ g (shiftSwap m w₀ z))) s := by
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  have h1 := h.dist_le (hst hx) (hst hy)
  rw [(shiftSwap m w₀).dist_eq] at h1
  refine le_trans ?_ h1
  rw [iteratedFDeriv_comp_shiftSwap, iteratedFDeriv_comp_shiftSwap, dist_eq_norm, dist_eq_norm]
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    fun _ : Fin 2 ↦ (swapZeroLast m : Eₘ →L[ℝ] Eₘ)
  have hL : ∀ g, L g = g.compContinuousLinearMap fun _ ↦ (swapZeroLast m : Eₘ →L[ℝ] Eₘ) :=
    fun _ ↦ rfl
  rw [← hL, ← hL, ← map_sub, hL]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_)
  rw [Finset.prod_const]
  exact pow_le_one₀ (norm_nonneg _) (swapZeroLast m).toLinearIsometry.norm_toContinuousLinearMap_le

private lemma shiftSwap_flat (v : Eₘ) (x' : EuclideanSpace ℝ (Fin m)) :
    shiftSwap m v (WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) = shiftFlat m v x' := rfl

/-- **Lemma 6.29 in shifted zeroth-coordinate form.** For `Ω ⊆ {x₀ > v₀}` with flat boundary
portion `shiftFlat m v '' T` and normal obliqueness `κ ≤ |β₀|`, the weighted estimate (6.73)
holds with operator norms, with `C = C(m, α, λ, Λ, κ, diam Ω)`. -/
theorem lemma629_shift (h629 : Lemma629) {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {lam Lam κ d : ℝ} (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hκ : 0 < κ) (v : Eₘ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {Ω : Set Eₘ} {T : Set (EuclideanSpace ℝ (Fin m))}
        {a : Eₘ → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} {b : Eₘ → Eₘ} {c u : Eₘ → ℝ}
        {β : EuclideanSpace ℝ (Fin m) → Eₘ} {γ φ : EuclideanSpace ℝ (Fin m) → ℝ}
        {Du : Eₘ → Eₘ →L[ℝ] ℝ} {M₀ Mφ Mf : ℝ},
        IsOpen Ω → Bornology.IsBounded Ω → Metric.diam Ω = d →
        Ω ⊆ {x | v 0 < x 0} → IsOpen T → shiftFlat m v '' T ⊆ frontier Ω →
        (∀ x ∈ Ω, ∀ ξ : Eₘ, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j) →
        (∀ i j, (∀ x ∈ Ω, |a x i j| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ a x i j) Ω) →
        (∀ i, (∀ x ∈ Ω, |b x i| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α (fun x ↦ b x i) Ω) →
        ((∀ x ∈ Ω, |c x| ≤ Lam) ∧ HolderOnWith Lam.toNNReal α c Ω) →
        ContDiffOn ℝ 1 β T →
        (∀ i, (∀ x' ∈ T, |β x' i| ≤ Lam) ∧
          ∀ j, (∀ x' ∈ T, |fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
            HolderOnWith Lam.toNNReal α
              (fun x' ↦ fderiv ℝ (fun y ↦ β y i) x' (EuclideanSpace.single j 1)) T) →
        ContDiffOn ℝ 1 γ T → (∀ x' ∈ T, |γ x'| ≤ Lam) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ γ x' (EuclideanSpace.single j 1)| ≤ Lam) ∧
          HolderOnWith Lam.toNNReal α (fun x' ↦ fderiv ℝ γ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, κ ≤ |β x' 0|) →
        0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
        ContinuousOn u (Ω ∪ shiftFlat m v '' T) → ContDiffOn ℝ 2 u Ω →
        (∀ K ⊆ Ω ∪ shiftFlat m v '' T, IsCompact K →
          ∃ K_u : ℝ≥0, HolderOnWith K_u α (iteratedFDeriv ℝ 2 u) (K ∩ Ω)) →
        ContinuousOn Du (Ω ∪ shiftFlat m v '' T) → EqOn Du (fderiv ℝ u) Ω →
        (∀ x ∈ Ω, |u x| ≤ M₀) →
        ContDiffOn ℝ 1 φ T → (∀ x' ∈ T, |φ x'| ≤ Mφ) →
        (∀ j, (∀ x' ∈ T, |fderiv ℝ φ x' (EuclideanSpace.single j 1)| ≤ Mφ) ∧
          HolderOnWith Mφ.toNNReal α (fun x' ↦ fderiv ℝ φ x' (EuclideanSpace.single j 1)) T) →
        (∀ x' ∈ T, γ x' * u (shiftFlat m v x') + Du (shiftFlat m v x') (β x') = φ x') →
        (∀ x ∈ Ω, |nonDivergenceOp a b c u x| ≤ Mf) →
        HolderOnWith Mf.toNNReal α (nonDivergenceOp a b c u) Ω →
        ∀ x ∈ Ω, flatDist Ω T v x * ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          flatDist Ω T v x ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
          ∀ y ∈ Ω, min (flatDist Ω T v x) (flatDist Ω T v y) ^ (2 + (α : ℝ)) *
              ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨C₀, hC₀, h⟩ := h629 (m := m) (d := d) hα hα1 hlam hLam hκ
  refine ⟨((m : ℝ) + 1) ^ 2 * C₀, by positivity, ?_⟩
  intro Ω T a b c u β γ φ Du M₀ Mφ Mf hΩo hΩb hΩd hΩv hTo hTfr hell ha hb hc hβ1 hβ hγ1 hγ0
    hγd hκβ hM₀ hMφ hMf huc hu2 huh hDuc hDu hu0 hφ1 hφ0 hφd hbc hf0 hfh
  have hPi : ∀ w : Eₘ, ∀ i, swapZeroLast m w i = w (Equiv.swap 0 (Fin.last m) i) :=
    swapZeroLast_apply'
  have hσσ : ∀ i : Fin (m + 1), Equiv.swap 0 (Fin.last m) (Equiv.swap 0 (Fin.last m) i) = i :=
    Equiv.swap_apply_self _ _
  have hPP : ∀ w : Eₘ, (swapZeroLast m : Eₘ →L[ℝ] Eₘ) (swapZeroLast m w) = w :=
    swapZeroLast_swapZeroLast'
  have hfr : frontier (shiftSwap m v ⁻¹' Ω) = shiftSwap m v ⁻¹' frontier Ω :=
    ((shiftSwap m v).toHomeomorph.preimage_frontier Ω).symm
  have hιT : shiftSwap m v '' ((fun x' : EuclideanSpace ℝ (Fin m) ↦
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) '' T) = shiftFlat m v '' T := by
    rw [image_image]
    rfl
  have hmaps : MapsTo (shiftSwap m v) (shiftSwap m v ⁻¹' Ω ∪ (fun x' : EuclideanSpace ℝ (Fin m) ↦
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) '' T) (Ω ∪ shiftFlat m v '' T) := by
    rintro z (hz | ⟨x', hx', rfl⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨x', hx', rfl⟩
  have hτcd : ContDiff ℝ 2 (shiftSwap m v) :=
    (swapZeroLast m).toContinuousLinearEquiv.contDiff.add contDiff_const
  have hfun : nonDivergenceOp
      (fun z ↦ Matrix.of fun i j ↦
        a (shiftSwap m v z) (Equiv.swap 0 (Fin.last m) i) (Equiv.swap 0 (Fin.last m) j))
      (fun z ↦ swapZeroLast m (b (shiftSwap m v z))) (fun z ↦ c (shiftSwap m v z))
      (fun z ↦ u (shiftSwap m v z)) = fun z ↦ nonDivergenceOp a b c u (shiftSwap m v z) :=
    funext (nonDivergenceOp_comp_shiftSwap v a b c u)
  have key := @h (shiftSwap m v ⁻¹' Ω) T
    (fun z ↦ Matrix.of fun i j ↦
      a (shiftSwap m v z) (Equiv.swap 0 (Fin.last m) i) (Equiv.swap 0 (Fin.last m) j))
    (fun z ↦ swapZeroLast m (b (shiftSwap m v z))) (fun z ↦ c (shiftSwap m v z))
    (fun z ↦ u (shiftSwap m v z)) (fun x' ↦ swapZeroLast m (β x')) γ φ
    (fun z ↦ (Du (shiftSwap m v z)).comp (swapZeroLast m : Eₘ →L[ℝ] Eₘ)) M₀ Mφ Mf
  simp only at key
  rw [hfun] at key
  obtain ⟨k1, k2⟩ := key (hΩo.preimage (shiftSwap m v).continuous)
    (by
      rw [← (shiftSwap m v).image_symm]
      exact (shiftSwap m v).symm.isometry.lipschitzWith.isBounded_image hΩb)
    (((shiftSwap m v).diam_preimage Ω).trans hΩd)
    (fun z hz ↦ by
      have h1 := hΩv hz
      simp only [mem_ofPred_eq, shiftSwap_apply, PiLp.add_apply, hPi,
        Equiv.swap_apply_left] at h1 ⊢
      linarith)
    hTo
    (by
      rintro _ ⟨x', hx', rfl⟩
      rw [hfr]
      exact hTfr (mem_image_of_mem (shiftFlat m v) hx'))
    (fun z hz ξ ↦ by
      have h1 := hell _ hz (swapZeroLast m ξ)
      rw [LinearIsometryEquiv.norm_map] at h1
      refine h1.trans (le_of_eq ?_)
      exact (Fintype.sum_equiv (Equiv.swap 0 (Fin.last m)) _ _ fun i ↦
        Fintype.sum_equiv (Equiv.swap 0 (Fin.last m)) _ _ fun j ↦ by
          simp only [Matrix.of_apply, hPi, hσσ]).symm)
    (fun i j ↦ ⟨fun z hz ↦ (ha _ _).1 _ hz, holderOnWith_comp_shiftSwap v (ha _ _).2⟩)
    (fun i ↦ ⟨fun z hz ↦ by rw [hPi]; exact (hb _).1 _ hz, by
      simpa only [hPi] using holderOnWith_comp_shiftSwap v (hb (Equiv.swap 0 (Fin.last m) i)).2⟩)
    ⟨fun z hz ↦ hc.1 _ hz, holderOnWith_comp_shiftSwap v hc.2⟩
    ((swapZeroLast m : Eₘ →L[ℝ] Eₘ).contDiff.comp_contDiffOn hβ1)
    (fun i ↦ by simpa only [hPi] using hβ (Equiv.swap 0 (Fin.last m) i))
    hγ1 hγ0 hγd
    (fun x' hx' ↦ by rw [hPi, Equiv.swap_apply_right]; exact hκβ x' hx')
    hM₀ hMφ hMf
    (huc.comp (shiftSwap m v).continuous.continuousOn hmaps)
    (hu2.comp hτcd.contDiffOn fun z hz ↦ hz)
    (fun K hK hKc ↦ by
      obtain ⟨Ku, hKu⟩ := huh (shiftSwap m v '' K)
        (by rintro _ ⟨z, hz, rfl⟩; exact hmaps (hK hz)) (hKc.image (shiftSwap m v).continuous)
      exact ⟨Ku, holderOnWith_iteratedFDeriv_comp_shiftSwap v
        (s := K ∩ shiftSwap m v ⁻¹' Ω) (t := shiftSwap m v '' K ∩ Ω)
        (fun z hz ↦ ⟨mem_image_of_mem _ hz.1, hz.2⟩) hKu⟩)
    ((hDuc.comp (shiftSwap m v).continuous.continuousOn hmaps).clm_comp continuousOn_const)
    (fun z hz ↦ by simp only; rw [fderiv_comp_shiftSwap, hDu hz])
    (fun z hz ↦ hu0 _ hz) hφ1 hφ0 hφd
    (fun x' hx' ↦ by rw [ContinuousLinearMap.comp_apply, hPP]; exact hbc x' hx')
    (fun z hz ↦ hf0 _ hz) (holderOnWith_comp_shiftSwap v hfh)
  -- transfer back to `Ω`
  have hδ : ∀ z, infDist z (frontier (shiftSwap m v ⁻¹' Ω) \ (fun x' : EuclideanSpace ℝ (Fin m) ↦
      WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) x'.ofLp 0)) '' T) =
      flatDist Ω T v (shiftSwap m v z) := by
    intro z
    rw [flatDist, ← Metric.infDist_image (shiftSwap m v).isometry,
      image_sdiff (shiftSwap m v).injective, hfr, (shiftSwap m v).surjective.image_preimage, hιT]
  have hS : 0 ≤ C₀ * (M₀ + Mφ + Mf) := by positivity
  have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [m.cast_nonneg (α := ℝ)]
  have hsum1 : ∑ _k : Fin (m + 1), C₀ * (M₀ + Mφ + Mf) = ((m : ℝ) + 1) * (C₀ * (M₀ + Mφ + Mf)) := by
    simp
  have hsum2 : ∑ _k : Fin (m + 1), ∑ _l : Fin (m + 1), C₀ * (M₀ + Mφ + Mf) =
      ((m : ℝ) + 1) ^ 2 * C₀ * (M₀ + Mφ + Mf) := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  intro x hx
  set z := (shiftSwap m v).symm x with hzdef
  have hxz : shiftSwap m v z = x := (shiftSwap m v).apply_symm_apply x
  have hz : z ∈ shiftSwap m v ⁻¹' Ω := by rw [mem_preimage, hxz]; exact hx
  have hδz := hδ z
  rw [hxz] at hδz
  have hd2 : ∀ (w : Eₘ) (k l : Fin (m + 1)),
      iteratedFDeriv ℝ 2 u (shiftSwap m v w)
        ![EuclideanSpace.single k 1, EuclideanSpace.single l 1] =
      iteratedFDeriv ℝ 2 (fun z ↦ u (shiftSwap m v z)) w
        ![EuclideanSpace.single (Equiv.swap 0 (Fin.last m) k) 1,
          EuclideanSpace.single (Equiv.swap 0 (Fin.last m) l) 1] := by
    intro w k l
    rw [iteratedFDeriv_comp_shiftSwap_single, hσσ, hσσ]
  have hδ0 : 0 ≤ flatDist Ω T v x := infDist_nonneg
  refine ⟨?_, ?_, ?_⟩
  · refine (mul_le_mul_of_nonneg_left (norm_le_sum_norm_apply_single _) hδ0).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hsum1.le.trans ?_)
    · have h1 := k1 (Equiv.swap 0 (Fin.last m) k) z hz
      rw [hδz, fderiv_comp_shiftSwap, ContinuousLinearMap.comp_apply, hxz] at h1
      erw [swapZeroLast_single, hσσ] at h1
      simpa only [Real.norm_eq_abs] using h1
    · calc ((m : ℝ) + 1) * (C₀ * (M₀ + Mφ + Mf))
          ≤ ((m : ℝ) + 1) * (((m : ℝ) + 1) * (C₀ * (M₀ + Mφ + Mf))) :=
            le_mul_of_one_le_left (by positivity) hm1
        _ = ((m : ℝ) + 1) ^ 2 * C₀ * (M₀ + Mφ + Mf) := by ring
  · refine (mul_le_mul_of_nonneg_left (norm_le_sum_abs_apply_vec _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (hsum2.le.trans (le_of_eq (by ring)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h1 := (k2 (Equiv.swap 0 (Fin.last m) k) (Equiv.swap 0 (Fin.last m) l)).1 z hz
    rw [hδz, ← hd2, hxz] at h1
    exact h1
  · intro y hy
    set zy := (shiftSwap m v).symm y with hzydef
    have hyz : shiftSwap m v zy = y := (shiftSwap m v).apply_symm_apply y
    have hzy : zy ∈ shiftSwap m v ⁻¹' Ω := by rw [mem_preimage, hyz]; exact hy
    have hδzy := hδ zy
    rw [hyz] at hδzy
    have hdist : dist z zy = dist x y := by rw [← (shiftSwap m v).dist_eq, hxz, hyz]
    refine (mul_le_mul_of_nonneg_left (norm_le_sum_abs_apply_vec _)
      (Real.rpow_nonneg (le_min infDist_nonneg infDist_nonneg) _)).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun k _ ↦ ?_).trans (le_of_eq (show ∑ _k : Fin (m + 1),
      ∑ _l : Fin (m + 1), C₀ * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) = _ from by
        rw [← Finset.sum_mul, ← Finset.sum_mul, hsum2]))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have h1 := (k2 (Equiv.swap 0 (Fin.last m) k) (Equiv.swap 0 (Fin.last m) l)).2 z hz zy hzy
    rw [hδz, hδzy, ← hd2, ← hd2, hxz, hyz, hdist] at h1
    rwa [sub_apply]

end ReactionDiffusionLib.ObliqueProblem.Thm630
