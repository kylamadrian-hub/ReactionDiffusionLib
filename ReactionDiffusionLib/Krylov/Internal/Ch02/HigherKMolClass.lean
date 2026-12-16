/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.HigherKMolDeriv

/-!
# Mollification in `x` of `C^{1,2}(Ω̄)` functions

For `v ∈ C^{1,2}(ℝ^{d+1}_T)‾` (`IsC12BarWitness`) and a kernel family `K`, the functions
`xmol v (K β)`, `xmol v_t (K β)` form a `C^{1,k+2}(Ω̄)` witness for every `k`
(`isC1k2BarWitness_xmol`): `x`-derivatives fall on the kernel, the `t`-derivative on `v`.
Moreover, derivatives may be moved from the kernel to `v` (`xmol_kernel_deriv_eq`), and such
identities pass to `L_2` limits (`xmol_ae_eq_of_tendsto`).
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.HigherK

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

variable {d : ℕ} {T : WithBot ℝ}

theorem xmol_eq_conv (v : ℝ × (Fin d → ℝ) → ℂ) (k : (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) :
    xmol v k z = ∫ x, v (z.1, x) * (k (z.2 - x) : ℂ) := by
  rw [xmol, ← integral_sub_left_eq_self _ volume z.2]
  simp

theorem continuous_slice {v : ℝ × (Fin d → ℝ) → ℂ} (hv : ContinuousOn v (halfSpace d T))
    {t : ℝ} (ht : t ∈ halfLine T) : Continuous fun x : Fin d → ℝ => v (t, x) :=
  hv.comp_continuous (continuous_const.prodMk continuous_id) fun _ => ht

theorem integrable_slice_mul {v : ℝ × (Fin d → ℝ) → ℂ} (hv : ContinuousOn v (halfSpace d T))
    {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) (hks : HasCompactSupport k) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ halfSpace d T) : Integrable fun x => v (z.1, z.2 - x) * (k x : ℂ) :=
  ((continuous_slice hv hz).comp (continuous_const.sub continuous_id)).mul
    (Complex.continuous_ofReal.comp hk) |>.integrable_of_hasCompactSupport
    ((hks.comp_left Complex.ofReal_zero).mul_left)

/-- `x`-derivatives of `xmol v (K β)` fall on the kernel. -/
theorem hasDerivAt_xmol_space {v : ℝ × (Fin d → ℝ) → ℂ} (hv : ContinuousOn v (halfSpace d T))
    {C : ℝ} (hC : ∀ z ∈ halfSpace d T, ‖v z‖ ≤ C) {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ}
    (hK : IsKernelFamily K) (β : Fin d → ℕ) (j : Fin d) {z : ℝ × (Fin d → ℝ)}
    (hz : z ∈ halfSpace d T) :
    HasDerivAt (fun s => xmol v (K β) (z.1, Function.update z.2 j s))
      (xmol v (K (β + Pi.single j 1)) z) (z.2 j) := by
  simp_rw [xmol_eq_conv]
  exact hasDerivAt_conv_kernel (continuous_slice hv hz).aestronglyMeasurable
    (fun x => hC _ hz) (hK β).1 (hK β).2.1 (hK _).1 (hK _).2.1 ((hK β).2.2 j) z.2

/-- The `t`-derivative of `xmol v k` is `xmol v_t k`. -/
theorem hasDerivAt_xmol_time {v vt : ℝ × (Fin d → ℝ) → ℂ}
    (hv : ContinuousOn v (halfSpace d T))
    (hd : ∀ z ∈ halfSpace d T, HasDerivAt (fun s : ℝ => v (s, z.2)) (vt z) z.1)
    (hvt : ContinuousOn vt (halfSpace d T)) {C : ℝ} (hC : ∀ z ∈ halfSpace d T, ‖vt z‖ ≤ C)
    {k : (Fin d → ℝ) → ℝ} (hk : Continuous k) (hks : HasCompactSupport k)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ halfSpace d T) :
    HasDerivAt (fun s => xmol v k (s, z.2)) (xmol vt k z) z.1 := by
  have hki : Integrable fun x => (k x : ℂ) :=
    (Complex.continuous_ofReal.comp hk).integrable_of_hasCompactSupport
      (hks.comp_left Complex.ofReal_zero)
  have hU : halfLine T ∈ 𝓝 z.1 := (isOpen_halfLine T).mem_nhds hz
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (x₀ := z.1)
    (F := fun s x => v (s, z.2 - x) * (k x : ℂ)) (F' := fun s x => vt (s, z.2 - x) * (k x : ℂ))
    hU (Filter.mem_of_superset hU fun s hs =>
      (integrable_slice_mul hv hk hks (z := (s, z.2)) hs).aestronglyMeasurable)
    (integrable_slice_mul hv hk hks hz)
    (integrable_slice_mul hvt hk hks hz).aestronglyMeasurable (bound := fun x => C * ‖(k x : ℂ)‖)
    (Eventually.of_forall fun x s hs => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hC _ hs) (norm_nonneg _))
    (hki.norm.const_mul C)
    (Eventually.of_forall fun x s hs => (hd (s, z.2 - x) hs).mul_const _)
  exact key.2

theorem mem_closure_halfSpace_iff {z : ℝ × (Fin d → ℝ)} :
    z ∈ closure (halfSpace d T) ↔ z.1 ∈ closure (halfLine T) := by
  rw [halfSpace_eq_prod, closure_prod_eq, closure_univ, mem_prod]
  simp

/-- `xmol v k` is bounded and continuous in `Ω` and extends continuously to `Ω̄`. -/
theorem isBddContExtendsToClosure_xmol {v : ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsBddContExtendsToClosure (halfSpace d T) v) {k : (Fin d → ℝ) → ℝ}
    (hk : Continuous k) (hks : HasCompactSupport k) :
    IsBddContExtendsToClosure (halfSpace d T) (xmol v k) := by
  obtain ⟨⟨C, hC⟩, -, G, hG, hGv⟩ := hv
  have hcl : ∀ z ∈ closure (halfSpace d T), ∀ x : Fin d → ℝ,
      (z.1, z.2 - x) ∈ closure (halfSpace d T) := fun z hz x => by
    rw [mem_closure_halfSpace_iff] at hz ⊢; exact hz
  have hGC : ∀ z ∈ closure (halfSpace d T), ‖G z‖ ≤ C := by
    have hcs : IsClosed (closure (halfSpace d T) ∩ G ⁻¹' closedBall 0 C) :=
      hG.preimage_isClosed_of_isClosed isClosed_closure isClosed_closedBall
    intro z hz
    have hsub : halfSpace d T ⊆ closure (halfSpace d T) ∩ G ⁻¹' closedBall 0 C :=
      fun y hy => ⟨subset_closure hy, by
        rw [mem_preimage, mem_closedBall, dist_zero_right, hGv hy]; exact hC y hy⟩
    have := (closure_minimal hsub hcs) hz
    simpa using this.2
  have hki : Integrable fun x => (k x : ℂ) :=
    (Complex.continuous_ofReal.comp hk).integrable_of_hasCompactSupport
      (hks.comp_left Complex.ofReal_zero)
  have hcont : ContinuousOn (xmol G k) (closure (halfSpace d T)) := by
    refine continuousOn_of_dominated (bound := fun x => C * ‖(k x : ℂ)‖) (fun z hz => ?_)
      (fun z hz => Eventually.of_forall fun x => ?_) (hki.norm.const_mul C)
      (Eventually.of_forall fun x => ?_)
    · exact ((hG.comp_continuous ((continuous_const.prodMk (continuous_const.sub
        continuous_id))) fun x => hcl z hz x).mul
          (Complex.continuous_ofReal.comp hk)).aestronglyMeasurable
    · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hGC _ (hcl z hz x)) (norm_nonneg _)
    · exact (hG.comp (continuous_fst.prodMk (continuous_snd.sub continuous_const)).continuousOn
        fun z hz => hcl z hz x).mul continuousOn_const
  have heq : EqOn (xmol G k) (xmol v k) (halfSpace d T) := fun z hz => by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [hGv (show (z.1, z.2 - x) ∈ halfSpace d T from hz)]
  refine ⟨⟨C * ∫ x, ‖(k x : ℂ)‖, fun z hz => ?_⟩,
    (hcont.mono subset_closure).congr heq.symm, xmol G k, hcont, heq⟩
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (hki.norm.const_mul C) (Eventually.of_forall fun x => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hC _ hz) (norm_nonneg _)

/-- **Mollification of a `C^{1,2}(Ω̄)` function is a `C^{1,k+2}(Ω̄)` witness** for every `k`. -/
theorem isC1k2BarWitness_xmol {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx) {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ}
    (hK : IsKernelFamily K) (k : ℕ) :
    IsC1k2BarWitness k (halfSpace d T) (fun β => xmol v (K β)) (fun β => xmol vt (K β)) := by
  obtain ⟨hdt, -, -, hb, hbt, -, -⟩ := hv
  obtain ⟨⟨C, hC⟩, hvc, -⟩ := id hb
  obtain ⟨⟨Ct, hCt⟩, hvtc, -⟩ := id hbt
  exact ⟨⟨fun β j _ z hz => hasDerivAt_xmol_space hvc hC hK β j hz,
      fun β _ => isBddContExtendsToClosure_xmol hb (hK β).1 (hK β).2.1⟩,
    fun β _ z hz => hasDerivAt_xmol_time hvc hdt hvtc hCt (hK β).1 (hK β).2.1 hz,
    fun β _ => isBddContExtendsToClosure_xmol hbt (hK β).1 (hK β).2.1⟩

/-- **Moving a derivative from the kernel to the function**: if `w = D_j v` in `Ω` (both
bounded and continuous) and `k' = D_j k`, then `xmol v k' = xmol w k` in `Ω`. -/
theorem xmol_kernel_deriv_eq {v w : ℝ × (Fin d → ℝ) → ℂ} (hv : ContinuousOn v (halfSpace d T))
    {C : ℝ} (hC : ∀ z ∈ halfSpace d T, ‖v z‖ ≤ C) (hw : ContinuousOn w (halfSpace d T))
    {Cw : ℝ} (hCw : ∀ z ∈ halfSpace d T, ‖w z‖ ≤ Cw) {j : Fin d}
    (hd : ∀ z ∈ halfSpace d T,
      HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 j s)) (w z) (z.2 j))
    {K : (Fin d → ℕ) → (Fin d → ℝ) → ℝ} (hK : IsKernelFamily K) (β : Fin d → ℕ)
    {z : ℝ × (Fin d → ℝ)} (hz : z ∈ halfSpace d T) :
    xmol v (K (β + Pi.single j 1)) z = xmol w (K β) z := by
  have h1 := hasDerivAt_xmol_space hv hC hK β j hz
  have h2 := hasDerivAt_conv_fun (a := fun x => v (z.1, x)) (a' := fun x => w (z.1, x))
    (continuous_slice hv hz) (continuous_slice hw hz) (fun x => hCw _ hz)
    (fun x => hd (z.1, x) hz) (hK β).1 (hK β).2.1 z.2
  exact h1.unique h2

/-- Identities between mollifications pass to `L_2(ℝ^{d+1}_T)` limits. -/
theorem xmol_ae_eq_of_tendsto {g h : ℝ × (Fin d → ℝ) → ℂ} {gm hm : ℕ → ℝ × (Fin d → ℝ) → ℂ}
    (hgm : ∀ m, MemLp (gm m) 2 (volume.restrict (halfSpace d T)))
    (hhm : ∀ m, MemLp (hm m) 2 (volume.restrict (halfSpace d T)))
    (hg : MemLp g 2 (volume.restrict (halfSpace d T)))
    (hh : MemLp h 2 (volume.restrict (halfSpace d T)))
    (hgl : Tendsto (fun m => eLpNorm (gm m - g) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0))
    (hhl : Tendsto (fun m => eLpNorm (hm m - h) 2 (volume.restrict (halfSpace d T))) atTop (𝓝 0))
    {k₁ k₂ : (Fin d → ℝ) → ℝ} (hk₁ : Continuous k₁) (hks₁ : HasCompactSupport k₁)
    (hk₂ : Continuous k₂) (hks₂ : HasCompactSupport k₂)
    (heq : ∀ m, ∀ z ∈ halfSpace d T, xmol (gm m) k₁ z = xmol (hm m) k₂ z) :
    xmol g k₁ =ᵐ[volume.restrict (halfSpace d T)] xmol h k₂ := by
  set ν := volume.restrict (halfSpace d T)
  set c₁ := ∫⁻ x, ‖(k₁ x : ℂ)‖ₑ
  set c₂ := ∫⁻ x, ‖(k₂ x : ℂ)‖ₑ
  have hbound : ∀ m, eLpNorm (xmol g k₁ - xmol h k₂) 2 ν ≤
      c₁ * eLpNorm (gm m - g) 2 ν + c₂ * eLpNorm (hm m - h) 2 ν := by
    intro m
    have e : xmol g k₁ - xmol h k₂ =ᵐ[ν] -xmol (gm m - g) k₁ + xmol (hm m - h) k₂ := by
      filter_upwards [xmol_sub_ae (hgm m) hg hk₁ hks₁, xmol_sub_ae (hhm m) hh hk₂ hks₂,
        ae_restrict_mem (isOpen_halfSpace d T).measurableSet] with z h1 h2 hz
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply] at h1 h2 ⊢
      rw [h1, h2, heq m z hz]
      ring
    rw [eLpNorm_congr_ae e]
    refine (eLpNorm_add_le (by norm_num)).trans ?_
    rw [eLpNorm_neg]
    exact add_le_add (eLpNorm_xmol_le ((hgm m).aestronglyMeasurable.sub
      hg.aestronglyMeasurable) hk₁.measurable) (eLpNorm_xmol_le ((hhm m).aestronglyMeasurable.sub
      hh.aestronglyMeasurable) hk₂.measurable)
  have hT : Tendsto (fun m => c₁ * eLpNorm (gm m - g) 2 ν + c₂ * eLpNorm (hm m - h) 2 ν)
      atTop (𝓝 0) := by
    simpa using (ENNReal.Tendsto.const_mul hgl (Or.inr (lintegral_kernel_lt_top hk₁ hks₁).ne)).add
      (ENNReal.Tendsto.const_mul hhl (Or.inr (lintegral_kernel_lt_top hk₂ hks₂).ne))
  have h0 : eLpNorm (xmol g k₁ - xmol h k₂) 2 ν = 0 :=
    le_antisymm (ge_of_tendsto' hT hbound) zero_le
  rw [eLpNorm_eq_zero_iff two_ne_zero] at h0
  filter_upwards [h0] with z hz
  simpa [sub_eq_zero] using hz

end ReactionDiffusionLib.Krylov.HigherK

end
