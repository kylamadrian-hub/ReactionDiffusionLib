/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.N.ReactN
public import ReactionDiffusionLib.Competition.Internal.N.IsLVnMild
public import ReactionDiffusionLib.Competition.Internal.Regularity.System2

/-!
# Classical regularity of mild solutions of the `n`-species competition system

`lvn_classical`: for `dᵢ > 0` and bounded measurable data, every component of a solution in the
class `IsLVnMild d r A u₀ u` is continuous on `{t > 0}` and has functions `ut, ux, uxx` with
`HasC21 (u i) ut ux uxx {t > 0}` and `ut = dᵢ uxx + rᵢ uᵢ (1 − Σⱼ Aᵢⱼ uⱼ)` for `t > 0`.

Proof. `wᵢ(t, y) = uᵢ(t, √dᵢ y)` is a mild solution of a scalar unit-diffusion equation with the
reaction `lvnSrc` (`lvn_mild`). On a slab `(0, B)` with a time step `T` the scalar bootstrap runs
on all components together (`lvn_slab_C21`): level 1 (`∂ₓwⱼ` bounded) makes every `uⱼ`, hence every
reaction, Lipschitz in `x`; level 2 (`∂ₓwⱼ` Lipschitz and continuous) makes the `x`-derivatives
`lvnSrcX` of the reactions bounded, Lipschitz and continuous; `lv_scalar_C21` then gives `C^{2,1}`
on `(4T, B) × ℝ`. These slabs cover `{t > 0}`, and `uᵢ = wᵢ(·, ·/√dᵢ)`.
-/

public section

open ReactionDiffusionLib.Cauchy ReactionDiffusionLib.Comparison

namespace ReactionDiffusionLib.Competition.Internal.N

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy
  ReactionDiffusionLib.Competition.Internal.Regularity Real

variable {n : ℕ}

/-- A common bound of the components of a solution in the class `IsLVnMild`. -/
theorem lvn_bounds {d r : Fin n → ℝ} {A : Fin n → Fin n → ℝ} {u₀ : Fin n → ℝ → ℝ}
    {u : Fin n → ℝ × ℝ → ℝ} (hsol : IsLVnMild d r A u₀ u) :
    ∃ M, 0 ≤ M ∧ ∀ i t x, 0 < t → |u i (t, x)| ≤ M := by
  choose M hM using fun i => (hsol i).2.2.1
  refine ⟨∑ i, |M i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun i t x ht => ?_⟩
  rw [abs_of_nonneg ((hsol i).2.1 t x ht)]
  exact ((hM i t x ht).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun i => |M i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i))

/-- **Every component, rescaled in space, is a mild solution** of a unit-diffusion equation. -/
theorem lvn_mild {d r : Fin n → ℝ} {A : Fin n → Fin n → ℝ} {u₀ : Fin n → ℝ → ℝ}
    {u : Fin n → ℝ × ℝ → ℝ} {K : ℝ} (i : Fin n) (hd : 0 < d i) (hsol : IsLVnMild d r A u₀ u)
    (hu₀m : Measurable (u₀ i)) (hu₀ : ∀ x, |u₀ i x| ≤ K) :
    ∃ N, ∀ B, IsWholeLineMild (lvScale √(d i) (u i))
      (lvnSrc (r i) (fun j => -A i j) (lvScale √(d i) (u i)) fun j => lvScale √(d i) (u j))
      0 B N := by
  obtain ⟨M, hM0, hu⟩ := lvn_bounds hsol
  have hum : ∀ j, Measurable (u j) := fun j => (hsol j).1
  have hDi := (hsol i).2.2.2
  have hu' : ∀ j t x, 0 < t → |lvScale √(d i) (u j) (t, x)| ≤ M := fun j t x ht => hu j t _ ht
  have hFM := abs_lvnSrc_le (ρ := r i) (a := fun j => -A i j) hM0 (hu' i) hu'
  have hD : ∀ t y, 0 < t → lvScale √(d i) (u i) (t, y) =
      heatConv t (fun z => u₀ i (√(d i) * z)) y +
        duhamelTerm (lvnSrc (r i) (fun j => -A i j) (lvScale √(d i) (u i))
          fun j => lvScale √(d i) (u j)) t y := by
    intro t y ht
    simp only [lvScale]
    rw [hDi t _ ht, lv_conv_scale hd]
    unfold heatConv duhamelTerm
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun τ hτ => ?_)
    rw [uIoc_of_le ht.le] at hτ
    rw [lv_conv_scale hd (t - τ) y (fun z => r i * u i (τ, z) * (1 - ∑ j, A i j * u j (τ, z)))]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only
    rw [lvnSrc_of_pos hτ.1]
    simp only [lvScale, neg_mul, Finset.sum_neg_distrib]
    ring
  exact ⟨max K (max M (|r i| * M * (1 + ∑ j, |-A i j| * M))),
    lv_mild_of_duhamel (hu₀m.comp (measurable_const.mul measurable_id))
      (fun z => (hu₀ _).trans (le_max_left _ _))
      (measurable_lvnSrc (measurable_lvScale (hum i)) fun j => measurable_lvScale (hum j))
      (fun q => (hFM q).trans (le_max_of_le_right (le_max_right _ _)))
      (fun t x ht => (hu' i t x ht).trans (le_max_of_le_right (le_max_left _ _))) hD⟩

/-- The `x`-derivative of `w`, computed through the rescaled function `lvScale s w`. -/
@[expose] noncomputable def lvnUx (s : ℝ) (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  s⁻¹ * lvDx (lvScale s w) (p.1, s⁻¹ * p.2)

/-- **The coupled bootstrap on one slab**: if every rescaled component `uᵢ(t, sᵢ y)` is a mild
solution with a reaction of the form `lvnSrc`, then each of them is `C^{2,1}` on `(4T, B) × ℝ`. -/
theorem lvn_slab_C21 {u : Fin n → ℝ × ℝ → ℝ} {s ρ N : Fin n → ℝ} {a : Fin n → Fin n → ℝ}
    {M B T : ℝ} (hs : ∀ i, 0 < s i) (hM0 : 0 ≤ M) (hub : ∀ j t x, 0 < t → |u j (t, x)| ≤ M)
    (hW : ∀ i, IsWholeLineMild (lvScale (s i) (u i))
      (lvnSrc (ρ i) (a i) (lvScale (s i) (u i)) fun j => lvScale (s i) (u j)) 0 B (N i))
    (hT : 0 < T) (i : Fin n) :
    HasC21 (lvScale (s i) (u i))
      (fun p => lvDx (lvDx (lvScale (s i) (u i))) p +
        lvnSrc (ρ i) (a i) (lvScale (s i) (u i)) (fun j => lvScale (s i) (u j)) p)
      (lvDx (lvScale (s i) (u i))) (lvDx (lvDx (lvScale (s i) (u i))))
      (Ioo (0 + 4 * T) B ×ˢ univ) := by
  have hsc : ∀ j, lvScale (s j)⁻¹ (lvScale (s j) (u j)) = u j := fun j => by
    funext p; simp only [lvScale]; rw [mul_inv_cancel_left₀ (hs j).ne']
  have hI₁ : Ioo (0 + T) B ⊆ Ioi 0 := fun t ht => by simp only [mem_Ioi]; linarith [ht.1]
  have hI₂₁ : Ioo (0 + 2 * T) B ⊆ Ioo (0 + T) B := Ioo_subset_Ioo_left (by linarith)
  have hI₂ : Ioo (0 + 2 * T) B ⊆ Ioi 0 := hI₂₁.trans hI₁
  have hI₄ : Ioo (0 + 4 * T) B ⊆ Ioi 0 := fun t ht => by simp only [mem_Ioi]; linarith [ht.1]
  have hJB : ∀ {e : ℝ}, 0 ≤ e → Ioo (0 + e) B ⊆ Ioo 0 B := fun he =>
    Ioo_subset_Ioo_left (by linarith)
  -- level 1 for every component
  have h1 := fun j => lv_level1 (hW j) hT
  have hbu : ∀ j, SlabBdd (u j) (Ioo (0 + T) B) := fun j =>
    ⟨M, hM0, fun t ht x => hub j t x (hI₁ ht)⟩
  have hlu : ∀ j, SlabLip (u j) (Ioo (0 + T) B) := fun j => by
    have h : SlabLip (lvScale (s j)⁻¹ (lvScale (s j) (u j))) (Ioo (0 + T) B) :=
      (h1 j).2.2.scale (s j)⁻¹
    rwa [hsc j] at h
  have hcu : ∀ j, ContinuousOn (u j) (Ioo 0 B ×ˢ univ) := fun j => by
    have h : ContinuousOn (lvScale (s j)⁻¹ (lvScale (s j) (u j))) (Ioo 0 B ×ˢ univ) :=
      ContinuousOn.lv_scale (hW j).continuousOn (s j)⁻¹
    rwa [hsc j] at h
  have hdu : ∀ j, ∀ t ∈ Ioo (0 + T) B, ∀ x,
      HasDerivAt (fun y => u j (t, y)) (lvnUx (s j) (u j) (t, x)) x := fun j t ht x => by
    have h : HasDerivAt (fun y => lvScale (s j)⁻¹ (lvScale (s j) (u j)) (t, y))
        (lvnUx (s j) (u j) (t, x)) x := lv_hasDerivAt_scale (h1 j).1 (s j)⁻¹ t ht x
    rwa [hsc j] at h
  have hQL : ∀ k, SlabLip (lvnSrc (ρ k) (a k) (lvScale (s k) (u k))
      fun j => lvScale (s k) (u j)) (Ioo (0 + T) B) := fun k =>
    slabLip_lvnSrc hI₁ ((hlu k).scale (s k)) (fun j => (hlu j).scale (s k))
      ((hbu k).scale (s k)) (fun j => (hbu j).scale (s k))
  -- level 2 for every component
  have h2 := fun j => lv_level2 (hW j) hT (hQL j)
  have hlUx : ∀ j, SlabLip (lvnUx (s j) (u j)) (Ioo (0 + 2 * T) B) := fun j =>
    ((h2 j).1.scale (s j)⁻¹).const_mul (s j)⁻¹
  have hbUx : ∀ j, SlabBdd (lvnUx (s j) (u j)) (Ioo (0 + 2 * T) B) := fun j =>
    (((h1 j).2.1.mono hI₂₁).scale (s j)⁻¹).const_mul (s j)⁻¹
  have hcUx : ∀ j, ContinuousOn (lvnUx (s j) (u j)) (Ioo (0 + 2 * T) B ×ˢ univ) := fun j =>
    continuousOn_const.mul (ContinuousOn.lv_scale (h2 j).2 (s j)⁻¹)
  -- the component `i`
  have hcV : ∀ {J : Set ℝ}, J ⊆ Ioo 0 B → ∀ j,
      ContinuousOn (lvScale (s i) (u j)) (J ×ˢ univ) := fun hJ j =>
    (ContinuousOn.lv_scale (hcu j) (s i)).mono (prod_mono hJ Subset.rfl)
  have h2B : Ioo (0 + 2 * T) B ⊆ Ioo 0 B := hJB (by linarith)
  have h4B : Ioo (0 + 4 * T) B ⊆ Ioo 0 B := hJB (by linarith)
  have hX : SlabLip (lvnSrcX (ρ i) (a i) (lvScale (s i) (u i)) (fun j => lvScale (s i) (u j))
        (lvDx (lvScale (s i) (u i))) fun j p => s i * lvnUx (s j) (u j) (p.1, s i * p.2))
        (Ioo (0 + 2 * T) B) ∧
      SlabBdd (lvnSrcX (ρ i) (a i) (lvScale (s i) (u i)) (fun j => lvScale (s i) (u j))
        (lvDx (lvScale (s i) (u i))) fun j p => s i * lvnUx (s j) (u j) (p.1, s i * p.2))
        (Ioo (0 + 2 * T) B) :=
    slabLip_lvnSrcX (((hlu i).scale (s i)).mono hI₂₁) (fun j => ((hlu j).scale (s i)).mono hI₂₁)
      (((hbu i).scale (s i)).mono hI₂₁) (fun j => ((hbu j).scale (s i)).mono hI₂₁) (h2 i).1
      (fun j => ((hlUx j).scale (s i)).const_mul (s i)) ((h1 i).2.1.mono hI₂₁)
      (fun j => ((hbUx j).scale (s i)).const_mul (s i))
  have hQx : ∀ t ∈ Ioo (0 + 2 * T) B, ∀ x, HasDerivAt
      (fun y => lvnSrc (ρ i) (a i) (lvScale (s i) (u i)) (fun j => lvScale (s i) (u j)) (t, y))
      (lvnSrcX (ρ i) (a i) (lvScale (s i) (u i)) (fun j => lvScale (s i) (u j))
        (lvDx (lvScale (s i) (u i))) (fun j p => s i * lvnUx (s j) (u j) (p.1, s i * p.2))
        (t, x)) x :=
    hasDerivAt_lvnSrc hI₂ (fun t ht => (h1 i).1 t (hI₂₁ ht))
      (fun j t ht => lv_hasDerivAt_scale (hdu j) (s i) t (hI₂₁ ht))
  have hQxc : ContinuousOn (lvnSrcX (ρ i) (a i) (lvScale (s i) (u i))
      (fun j => lvScale (s i) (u j)) (lvDx (lvScale (s i) (u i)))
      fun j p => s i * lvnUx (s j) (u j) (p.1, s i * p.2)) (Ioo (0 + 2 * T) B ×ˢ univ) :=
    continuousOn_lvnSrcX (hcV h2B i) (hcV h2B) (h2 i).2
      (fun j => continuousOn_const.mul (ContinuousOn.lv_scale (hcUx j) (s i)))
  exact lv_scalar_C21 (hW i) hT (hQL i) hQx hX.1 hX.2 hQxc
    (continuousOn_lvnSrc hI₄ (hcV h4B i) (hcV h4B))

/-- **Classical regularity of solutions of the `n`-species competition system**: every component
is continuous and `C^{2,1}` on `{t > 0}` and satisfies its equation there. -/
theorem lvn_classical {d r : Fin n → ℝ} {A : Fin n → Fin n → ℝ} {u₀ : Fin n → ℝ → ℝ}
    {u : Fin n → ℝ × ℝ → ℝ} {K : ℝ} (hd : ∀ i, 0 < d i) (hsol : IsLVnMild d r A u₀ u)
    (hu₀m : ∀ i, Measurable (u₀ i)) (hu₀ : ∀ i x, |u₀ i x| ≤ K) (i : Fin n) :
    ContinuousOn (u i) (Ioi 0 ×ˢ univ) ∧ ∃ ut ux uxx : ℝ × ℝ → ℝ,
      HasC21 (u i) ut ux uxx {p | 0 < p.1} ∧ ∀ p : ℝ × ℝ, 0 < p.1 →
        ut p = d i * uxx p + r i * u i p * (1 - ∑ j, A i j * u j p) := by
  obtain ⟨M, hM0, hub⟩ := lvn_bounds hsol
  choose N hW using fun k => lvn_mild k (hd k) hsol (hu₀m k) (hu₀ k)
  have hs0 : ∀ k, 0 < √(d k) := fun k => Real.sqrt_pos.2 (hd k)
  have hvc : lvScale (√(d i))⁻¹ (lvScale √(d i) (u i)) = u i := by
    funext p; simp only [lvScale]; rw [mul_inv_cancel_left₀ (hs0 i).ne']
  have hloc := fun (p : ℝ × ℝ) (hp : 0 < p.1) =>
    lvn_slab_C21 (B := p.1 + 1) (T := p.1 / 8) hs0 hM0 hub (fun k => hW k (p.1 + 1))
      (by positivity) i
  have hCw := hasC21_of_local (O := {p : ℝ × ℝ | 0 < p.1}) fun p hp =>
    ⟨_, (lv_slab_cover hp).2, (lv_slab_cover hp).1, hloc p hp⟩
  have hCu := hasC21_lvScale (√(d i))⁻¹ hCw
  rw [hvc] at hCu
  refine ⟨?_, _, _, _, hCu, fun p hp => ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, -⟩
    have h : ContinuousOn (lvScale (√(d i))⁻¹ (lvScale √(d i) (u i)))
        (Ioo 0 (t + 1) ×ˢ univ) :=
      ContinuousOn.lv_scale (hW i (t + 1)).continuousOn (√(d i))⁻¹
    rw [hvc] at h
    exact (h.continuousAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds
      ⟨⟨ht, lt_add_one t⟩, mem_univ _⟩)).continuousWithinAt
  · obtain ⟨t, x⟩ := p
    simp only at hp
    have e1 : √(d i) * ((√(d i))⁻¹ * x) = x := mul_inv_cancel_left₀ (hs0 i).ne' x
    have e2 : d i * ((√(d i))⁻¹ * (√(d i))⁻¹) = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (hd i).le, mul_inv_cancel₀ (hd i).ne']
    change lvDx (lvDx (lvScale √(d i) (u i))) (t, (√(d i))⁻¹ * x) +
      lvnSrc (r i) (fun j => -A i j) (lvScale √(d i) (u i)) (fun j => lvScale √(d i) (u j))
        (t, (√(d i))⁻¹ * x) =
      d i * ((√(d i))⁻¹ * ((√(d i))⁻¹ *
        lvDx (lvDx (lvScale √(d i) (u i))) (t, (√(d i))⁻¹ * x))) + _
    rw [lvnSrc_of_pos hp]
    simp only [lvScale, e1, neg_mul, Finset.sum_neg_distrib]
    generalize lvDx (lvDx (lvScale √(d i) (u i))) (t, (√(d i))⁻¹ * x) = X
    linear_combination (-X) * e2

end ReactionDiffusionLib.Competition.Internal.N

end
