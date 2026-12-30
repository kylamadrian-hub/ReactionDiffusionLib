/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Competition.Internal.Regularity.Setup

/-!
# Classical regularity of solutions of the competition system

`lv_classical`: for `d > 0` and bounded measurable `u₀`, `v₀`, a solution in the class
`IsLVMild d r a b u₀ v₀ u v` has functions `ut, ux, uxx, vt, vx, vxx` with
`HasC21 u ut ux uxx {t > 0}`, `HasC21 v vt vx vxx {t > 0}` and, for `t > 0`,

    ut = uxx + u(1 − u − av),   vt = d vxx + rv(1 − bu − v).

`lv_classical_of_unit` is the case of data with values in `[0, 1]`.

Proof. `u` and `ṽ(t, y) = v(t, √d y)` are mild solutions of scalar equations with the reactions
`lvSrc` (`lv_mild_u`, `lv_mild_v`). On a slab `(0, B)` with a time step `T` the bootstrap runs on
both components together (`lv_slab_C21`): level 1 (`w_x` bounded) makes both reactions Lipschitz
in `x`; level 2 (`w_x` Lipschitz and continuous) makes their `x`-derivatives `lvSrcX` bounded,
Lipschitz and continuous; `lv_scalar_C21` then gives `C^{2,1}` on `(4T, B) × ℝ`. These slabs
cover `{t > 0}` (`hasC21_of_local`), and `v = ṽ(·, ·/√d)` (`hasC21_lvScale`).
-/

public section

open ReactionDiffusionLib.Comparison

namespace ReactionDiffusionLib.Competition.Internal.Regularity

open Set Filter Topology MeasureTheory ReactionDiffusionLib.Competition.Internal.Cauchy Real

/-- `HasC21` is local. -/
theorem hasC21_of_local {w wt wx wxx : ℝ × ℝ → ℝ} {O : Set (ℝ × ℝ)}
    (h : ∀ p ∈ O, ∃ U, IsOpen U ∧ p ∈ U ∧ HasC21 w wt wx wxx U) : HasC21 w wt wx wxx O := by
  refine ⟨fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · obtain ⟨U, -, hpU, hU⟩ := h p hp; exact hU.hasDerivAt_t p hpU
  · obtain ⟨U, -, hpU, hU⟩ := h p hp; exact hU.hasDerivAt_x p hpU
  · obtain ⟨U, -, hpU, hU⟩ := h p hp; exact hU.hasDerivAt_xx p hpU
  · obtain ⟨U, hUo, hpU, hU⟩ := h p hp
    exact ((hU.continuousOn_t p hpU).continuousAt (hUo.mem_nhds hpU)).continuousWithinAt
  · obtain ⟨U, hUo, hpU, hU⟩ := h p hp
    exact ((hU.continuousOn_x p hpU).continuousAt (hUo.mem_nhds hpU)).continuousWithinAt
  · obtain ⟨U, hUo, hpU, hU⟩ := h p hp
    exact ((hU.continuousOn_xx p hpU).continuousAt (hUo.mem_nhds hpU)).continuousWithinAt

/-- `HasC21` under the space scaling `x ↦ c x`, on `{t > 0}`. -/
theorem hasC21_lvScale {w wt wx wxx : ℝ × ℝ → ℝ} (c : ℝ)
    (hw : HasC21 w wt wx wxx {p | 0 < p.1}) :
    HasC21 (lvScale c w) (lvScale c wt) (fun p => c * wx (p.1, c * p.2))
      (fun p => c * (c * wxx (p.1, c * p.2))) {p | 0 < p.1} := by
  have hmap : Continuous (fun p : ℝ × ℝ => ((p.1, c * p.2) : ℝ × ℝ)) := by fun_prop
  have hmaps : MapsTo (fun p : ℝ × ℝ => ((p.1, c * p.2) : ℝ × ℝ)) {p | 0 < p.1}
      {p | 0 < p.1} := fun _ hp => hp
  have hx : ∀ t ∈ Ioi (0 : ℝ), ∀ x, HasDerivAt (fun y => w (t, y)) (wx (t, x)) x :=
    fun t ht x => hw.hasDerivAt_x (t, x) ht
  have hxx : ∀ t ∈ Ioi (0 : ℝ), ∀ x, HasDerivAt (fun y => wx (t, y)) (wxx (t, x)) x :=
    fun t ht x => hw.hasDerivAt_xx (t, x) ht
  refine ⟨fun p hp => hw.hasDerivAt_t (p.1, c * p.2) hp,
    fun p hp => lv_hasDerivAt_scale hx c p.1 hp p.2,
    fun p hp => (lv_hasDerivAt_scale hxx c p.1 hp p.2).const_mul c,
    hw.continuousOn_t.comp hmap.continuousOn hmaps,
    continuousOn_const.mul (hw.continuousOn_x.comp hmap.continuousOn hmaps),
    continuousOn_const.mul (continuousOn_const.mul
      (hw.continuousOn_xx.comp hmap.continuousOn hmaps))⟩

/-- **The coupled bootstrap on one slab**: `u` and `vs` are `C^{2,1}` on `(4T, B) × ℝ`. -/
theorem lv_slab_C21 {d r a b K : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hsol : IsLVMild d r a b u₀ v₀ u v) (hu₀m : Measurable u₀) (hv₀m : Measurable v₀)
    (hu₀ : ∀ x, |u₀ x| ≤ K) (hv₀ : ∀ x, |v₀ x| ≤ K) {T : ℝ} (hT : 0 < T) (B : ℝ) :
    HasC21 u (fun p => lvDx (lvDx u) p + lvSrc 1 (-1) (-a) u v p) (lvDx u) (lvDx (lvDx u))
        (Ioo (0 + 4 * T) B ×ˢ univ) ∧
      HasC21 (lvScale √d v)
        (fun p => lvDx (lvDx (lvScale √d v)) p +
          lvSrc r (-r) (-(r * b)) (lvScale √d v) (lvScale √d u) p)
        (lvDx (lvScale √d v)) (lvDx (lvDx (lvScale √d v))) (Ioo (0 + 4 * T) B ×ˢ univ) := by
  obtain ⟨N₁, hU⟩ := lv_mild_u hsol hu₀m hu₀
  obtain ⟨N₂, hV⟩ := lv_mild_v hd hsol hv₀m hv₀
  obtain ⟨M, hM0, hub, hvb⟩ := lv_bounds hsol
  have hU := hU B
  have hV := hV B
  set s := √d with hs
  set c := s⁻¹ with hc
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  set vs := lvScale s v with hvsD
  set us := lvScale s u with husD
  have hvc : lvScale c vs = v := by
    funext p; simp only [hvsD, lvScale, hc]; rw [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  set I₁ := Ioo (0 + T) B
  set I₂ := Ioo (0 + 2 * T) B
  set I₄ := Ioo (0 + 4 * T) B
  have hI₁ : I₁ ⊆ Ioi 0 := fun t ht => by simp only [mem_Ioi]; linarith [ht.1]
  have hI₂₁ : I₂ ⊆ I₁ := Ioo_subset_Ioo_left (by linarith)
  have hI₂ : I₂ ⊆ Ioi 0 := hI₂₁.trans hI₁
  have hI₄ : I₄ ⊆ Ioi 0 := fun t ht => by simp only [mem_Ioi]; linarith [ht.1]
  have hJB : ∀ {e : ℝ}, 0 ≤ e → Ioo (0 + e) B ⊆ Ioo 0 B := fun he =>
    Ioo_subset_Ioo_left (by linarith)
  -- bounds
  have hbu : SlabBdd u I₁ := ⟨M, hM0, fun t ht x => hub t x (hI₁ ht)⟩
  have hbv : SlabBdd v I₁ := ⟨M, hM0, fun t ht x => hvb t x (hI₁ ht)⟩
  have hbvs : SlabBdd vs I₁ := ⟨M, hM0, fun t ht x => hvb t _ (hI₁ ht)⟩
  have hbus : SlabBdd us I₁ := ⟨M, hM0, fun t ht x => hub t _ (hI₁ ht)⟩
  -- level 1
  obtain ⟨hux, hbux, hlu⟩ := lv_level1 hU hT
  obtain ⟨hvsDx, hbvsx, hlvs⟩ := lv_level1 hV hT
  have hlv : SlabLip v I₁ := hvc ▸ hlvs.scale c
  have hlus : SlabLip us I₁ := hlu.scale s
  have hFuL : SlabLip (lvSrc 1 (-1) (-a) u v) (Ioo (0 + T) B) :=
    slabLip_lvSrc hI₁ hlu hlv hbu hbv
  have hFvL : SlabLip (lvSrc r (-r) (-(r * b)) vs us) (Ioo (0 + T) B) :=
    slabLip_lvSrc hI₁ hlvs hlus hbvs hbus
  -- level 2
  obtain ⟨hlux, hcux⟩ := lv_level2 hU hT hFuL
  obtain ⟨hlvsx, hcvsx⟩ := lv_level2 hV hT hFvL
  -- derivatives of the other components
  set Vx : ℝ × ℝ → ℝ := fun p => c * lvDx vs (p.1, c * p.2) with hVx
  set Ux : ℝ × ℝ → ℝ := fun p => s * lvDx u (p.1, s * p.2) with hUx
  have hdv : ∀ t ∈ I₁, ∀ x, HasDerivAt (fun y => v (t, y)) (Vx (t, x)) x := by
    intro t ht x
    have h := lv_hasDerivAt_scale hvsDx c t ht x
    rw [← hvc]; exact h
  have hdus : ∀ t ∈ I₁, ∀ x, HasDerivAt (fun y => us (t, y)) (Ux (t, x)) x :=
    lv_hasDerivAt_scale hux s
  have hlVx : SlabLip Vx I₂ := (hlvsx.scale c).const_mul c
  have hlUx : SlabLip Ux I₂ := ((hlux.scale s).const_mul s)
  have hbVx : SlabBdd Vx I₂ := ((hbvsx.mono hI₂₁).scale c).const_mul c
  have hbUx : SlabBdd Ux I₂ := ((hbux.mono hI₂₁).scale s).const_mul s
  have hcVx : ContinuousOn Vx (I₂ ×ˢ univ) := continuousOn_const.mul (ContinuousOn.lv_scale hcvsx c)
  have hcUx : ContinuousOn Ux (I₂ ×ˢ univ) := continuousOn_const.mul (ContinuousOn.lv_scale hcux s)
  -- continuity of the components
  have hcu : ∀ {J : Set ℝ}, J ⊆ Ioi 0 → J ⊆ Ioo 0 B → ContinuousOn u (J ×ˢ univ) :=
    fun _ hJ' => hU.continuousOn.mono (prod_mono hJ' Subset.rfl)
  have hcvs : ∀ {J : Set ℝ}, J ⊆ Ioi 0 → J ⊆ Ioo 0 B → ContinuousOn vs (J ×ˢ univ) :=
    fun _ hJ' => hV.continuousOn.mono (prod_mono hJ' Subset.rfl)
  have hcv : ∀ {J : Set ℝ}, J ⊆ Ioi 0 → J ⊆ Ioo 0 B → ContinuousOn v (J ×ˢ univ) :=
    fun hJ hJ' => hvc ▸ ContinuousOn.lv_scale (hcvs hJ hJ') c
  have hcus : ∀ {J : Set ℝ}, J ⊆ Ioi 0 → J ⊆ Ioo 0 B → ContinuousOn us (J ×ˢ univ) :=
    fun hJ hJ' => ContinuousOn.lv_scale (hcu hJ hJ') s
  have h2B : I₂ ⊆ Ioo 0 B := hJB (by linarith)
  have h4B : I₄ ⊆ Ioo 0 B := hJB (by linarith)
  -- the first component
  have hUx2 := slabLip_lvSrcX (c₁ := 1) (c₂ := -1) (c₃ := -a) (hlu.mono hI₂₁) (hlv.mono hI₂₁)
    (hbu.mono hI₂₁) (hbv.mono hI₂₁) hlux hlVx (hbux.mono hI₂₁) hbVx
  have hC1 := lv_scalar_C21 hU hT hFuL
    (hasDerivAt_lvSrc hI₂ (fun t ht => hux t (hI₂₁ ht)) (fun t ht => hdv t (hI₂₁ ht)))
    hUx2.1 hUx2.2 (continuousOn_lvSrcX (hcu hI₂ h2B) (hcv hI₂ h2B) hcux hcVx)
    (continuousOn_lvSrc hI₄ (hcu hI₄ h4B) (hcv hI₄ h4B))
  -- the second component
  have hVx2 := slabLip_lvSrcX (c₁ := r) (c₂ := -r) (c₃ := -(r * b)) (hlvs.mono hI₂₁)
    (hlus.mono hI₂₁) (hbvs.mono hI₂₁) (hbus.mono hI₂₁) hlvsx hlUx (hbvsx.mono hI₂₁) hbUx
  have hC2 := lv_scalar_C21 hV hT hFvL
    (hasDerivAt_lvSrc hI₂ (fun t ht => hvsDx t (hI₂₁ ht)) (fun t ht => hdus t (hI₂₁ ht)))
    hVx2.1 hVx2.2 (continuousOn_lvSrcX (hcvs hI₂ h2B) (hcus hI₂ h2B) hcvsx hcUx)
    (continuousOn_lvSrc hI₄ (hcvs hI₄ h4B) (hcus hI₄ h4B))
  exact ⟨hC1, hC2⟩

/-- Every point of `{t > 0}` lies in one of the slabs of `lv_slab_C21`. -/
theorem lv_slab_cover {p : ℝ × ℝ} (hp : 0 < p.1) :
    p ∈ Ioo (0 + 4 * (p.1 / 8)) (p.1 + 1) ×ˢ (univ : Set ℝ) ∧
      IsOpen (Ioo (0 + 4 * (p.1 / 8)) (p.1 + 1) ×ˢ (univ : Set ℝ)) :=
  ⟨⟨⟨by linarith, by linarith⟩, mem_univ _⟩, isOpen_Ioo.prod isOpen_univ⟩

/-- **Classical regularity of solutions of the competition system**. -/
theorem lv_classical {d r a b K : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hsol : IsLVMild d r a b u₀ v₀ u v) (hu₀m : Measurable u₀) (hv₀m : Measurable v₀)
    (hu₀ : ∀ x, |u₀ x| ≤ K) (hv₀ : ∀ x, |v₀ x| ≤ K) :
    ∃ ut ux uxx vt vx vxx : ℝ × ℝ → ℝ,
      HasC21 u ut ux uxx {p | 0 < p.1} ∧ HasC21 v vt vx vxx {p | 0 < p.1} ∧
      ∀ p : ℝ × ℝ, 0 < p.1 →
        ut p = uxx p + u p * (1 - u p - a * v p) ∧
          vt p = d * vxx p + r * v p * (1 - b * u p - v p) := by
  set s := √d with hs
  set c := s⁻¹ with hc
  have hs0 : 0 < s := Real.sqrt_pos.2 hd
  set vs := lvScale s v with hvsD
  have hvc : lvScale c vs = v := by
    funext p; simp only [hvsD, lvScale, hc]; rw [← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  have hloc := fun (p : ℝ × ℝ) (hp : 0 < p.1) =>
    lv_slab_C21 hd hsol hu₀m hv₀m hu₀ hv₀ (T := p.1 / 8) (by positivity) (p.1 + 1)
  have hCu := hasC21_of_local (O := {p : ℝ × ℝ | 0 < p.1}) fun p hp =>
    ⟨_, (lv_slab_cover hp).2, (lv_slab_cover hp).1, (hloc p hp).1⟩
  have hCvs := hasC21_of_local (O := {p : ℝ × ℝ | 0 < p.1}) fun p hp =>
    ⟨_, (lv_slab_cover hp).2, (lv_slab_cover hp).1, (hloc p hp).2⟩
  have hCv := hasC21_lvScale c hCvs
  rw [hvc] at hCv
  refine ⟨_, _, _, _, _, _, hCu, hCv, fun p hp => ?_⟩
  obtain ⟨t, x⟩ := p
  simp only at hp
  have e1 : s * (c * x) = x := by rw [hc, ← mul_assoc, mul_inv_cancel₀ hs0.ne', one_mul]
  have e2 : d * (c * c) = 1 := by
    rw [hc, ← mul_inv, ← sq, hs, Real.sq_sqrt hd.le, mul_inv_cancel₀ hd.ne']
  refine ⟨?_, ?_⟩
  · show lvDx (lvDx u) (t, x) + lvSrc 1 (-1) (-a) u v (t, x) = _
    rw [lvSrc_of_pos hp]
    ring
  · change lvDx (lvDx vs) (t, c * x) + lvSrc r (-r) (-(r * b)) vs (lvScale s u) (t, c * x) = _
    rw [lvSrc_of_pos hp]
    simp only [hvsD, lvScale, e1]
    have e3 : d * (c * (c * lvDx (lvDx (lvScale s v)) (t, c * x))) =
        (d * (c * c)) * lvDx (lvDx (lvScale s v)) (t, c * x) := by ring
    rw [e3, e2]
    ring

/-- `lv_classical` for data with values in `[0, 1]`. -/
theorem lv_classical_of_unit {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ × ℝ → ℝ} (hd : 0 < d)
    (hsol : IsLVMild d r a b u₀ v₀ u v) (hu₀m : Measurable u₀) (hv₀m : Measurable v₀)
    (hu₀ : ∀ x, 0 ≤ u₀ x ∧ u₀ x ≤ 1) (hv₀ : ∀ x, 0 ≤ v₀ x ∧ v₀ x ≤ 1) :
    ∃ ut ux uxx vt vx vxx : ℝ × ℝ → ℝ,
      HasC21 u ut ux uxx {p | 0 < p.1} ∧ HasC21 v vt vx vxx {p | 0 < p.1} ∧
      ∀ p : ℝ × ℝ, 0 < p.1 →
        ut p = uxx p + u p * (1 - u p - a * v p) ∧
          vt p = d * vxx p + r * v p * (1 - b * u p - v p) :=
  lv_classical (K := 1) hd hsol hu₀m hv₀m
    (fun x => abs_le.2 ⟨by linarith [(hu₀ x).1], (hu₀ x).2⟩)
    (fun x => abs_le.2 ⟨by linarith [(hv₀ x).1], (hv₀ x).2⟩)

end ReactionDiffusionLib.Competition.Internal.Regularity

end
