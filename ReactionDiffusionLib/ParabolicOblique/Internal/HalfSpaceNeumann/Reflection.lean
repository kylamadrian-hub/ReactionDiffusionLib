/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Reflection in one space coordinate and `W^{1,2}_p`

For `k : Fin d` let `σ_k(t, x) = (t, x¹, …, −x^k, …, x^d)` (`reflZ k`). This file proves:

* `σ_k` is an involutive homeomorphism and preserves Lebesgue measure on `ℝ × ℝ^d`;
* `IsW12pSobolev.comp_reflZ`: if `u ∈ W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1) then
  `u ∘ σ_k ∈ W^{1,2}_p(σ_k⁻¹ Ω)`, with Sobolev derivatives `u_t ∘ σ_k`, `s_i (D_i u) ∘ σ_k`,
  `s_i s_j (D_{ij} u) ∘ σ_k`, where `s_i = −1` for `i = k` and `s_i = 1` otherwise (`sgnK`);
* `IsW12pSobolev.congr_ae`: `W^{1,2}_p(Ω)` only depends on the a.e. class of `u`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The reflection `x ↦ (x¹, …, −x^k, …, x^d)` of `ℝ^d`. -/
def reflK (k : Fin d) (x : Fin d → ℝ) : Fin d → ℝ :=
  Function.update x k (-x k)

/-- The reflection `σ_k(t, x) = (t, x¹, …, −x^k, …, x^d)` of `ℝ × ℝ^d`. -/
def reflZ (k : Fin d) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, reflK k z.2)

/-- The sign `s_i = −1` if `i = k`, `s_i = 1` otherwise: `D_i (u ∘ σ_k) = s_i (D_i u) ∘ σ_k`. -/
def sgnK (k i : Fin d) : ℂ :=
  if i = k then -1 else 1

theorem sgnK_mul_self (k i : Fin d) : sgnK k i * sgnK k i = 1 := by
  unfold sgnK; split_ifs <;> norm_num

theorem norm_sgnK (k i : Fin d) : ‖sgnK k i‖ = 1 := by
  unfold sgnK; split_ifs <;> simp

@[simp] theorem reflK_apply_self (k : Fin d) (x : Fin d → ℝ) : reflK k x k = -x k := by
  simp [reflK]

theorem reflK_apply_of_ne {k i : Fin d} (h : i ≠ k) (x : Fin d → ℝ) : reflK k x i = x i := by
  simp [reflK, h]

theorem reflK_apply (k i : Fin d) (x : Fin d → ℝ) :
    reflK k x i = (if i = k then fun s : ℝ => -s else id) (x i) := by
  by_cases h : i = k
  · subst h; simp
  · simp [reflK_apply_of_ne h, h]

@[simp] theorem reflK_reflK (k : Fin d) (x : Fin d → ℝ) : reflK k (reflK k x) = x := by
  ext i
  by_cases h : i = k
  · subst h; simp
  · simp [reflK_apply_of_ne h]

@[simp] theorem reflZ_reflZ (k : Fin d) (z : ℝ × (Fin d → ℝ)) : reflZ k (reflZ k z) = z := by
  simp [reflZ]

@[simp] theorem reflZ_fst (k : Fin d) (z : ℝ × (Fin d → ℝ)) : (reflZ k z).1 = z.1 := rfl

theorem reflK_update_of_ne {k i : Fin d} (h : i ≠ k) (x : Fin d → ℝ) (s : ℝ) :
    reflK k (Function.update x i s) = Function.update (reflK k x) i s := by
  ext j
  by_cases hj : j = k
  · subst hj; simp [Function.update_of_ne (Ne.symm h)]
  · rw [reflK_apply_of_ne hj]
    by_cases hji : j = i
    · subst hji; simp
    · simp [Function.update_of_ne hji, reflK_apply_of_ne hj]

theorem reflK_update_self (k : Fin d) (x : Fin d → ℝ) (s : ℝ) :
    reflK k (Function.update x k s) = Function.update (reflK k x) k (-s) := by
  simp [reflK]

theorem continuous_reflK (k : Fin d) : Continuous (reflK k) :=
  continuous_id.update k (continuous_apply k).neg

theorem continuous_reflZ (k : Fin d) : Continuous (reflZ k) :=
  continuous_fst.prodMk ((continuous_reflK k).comp continuous_snd)

/-- `σ_k` as a homeomorphism. -/
def reflZHomeo (k : Fin d) : ℝ × (Fin d → ℝ) ≃ₜ ℝ × (Fin d → ℝ) where
  toFun := reflZ k
  invFun := reflZ k
  left_inv := reflZ_reflZ k
  right_inv := reflZ_reflZ k
  continuous_toFun := continuous_reflZ k
  continuous_invFun := continuous_reflZ k

theorem measurableEmbedding_reflZ (k : Fin d) : MeasurableEmbedding (reflZ k) :=
  (reflZHomeo k).toMeasurableEquiv.measurableEmbedding

theorem measurePreserving_reflK (k : Fin d) :
    MeasurePreserving (reflK k) (volume : Measure (Fin d → ℝ)) volume := by
  have h := measurePreserving_pi (fun _ : Fin d => (volume : Measure ℝ))
    (fun _ : Fin d => (volume : Measure ℝ))
    (f := fun i => if i = k then fun s : ℝ => -s else id) fun i => by
      by_cases hi : i = k
      · simpa [hi] using (Measure.measurePreserving_neg (volume : Measure ℝ))
      · simpa [hi] using MeasurePreserving.id (volume : Measure ℝ)
  have he : reflK k = fun x i => (if i = k then fun s : ℝ => -s else id) (x i) := by
    funext x i; exact reflK_apply k i x
  rw [he]
  exact h

theorem measurePreserving_reflZ (k : Fin d) :
    MeasurePreserving (reflZ k) (volume : Measure (ℝ × (Fin d → ℝ))) volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_reflK k)

/-- `σ_k` preserves `L_p` norms: `‖g ∘ σ_k‖_{L_p(σ_k⁻¹ Ω)} = ‖g‖_{L_p(Ω)}`. -/
theorem eLpNorm_comp_reflZ (k : Fin d) (Ω : Set (ℝ × (Fin d → ℝ))) {E : Type*}
    [NormedAddCommGroup E] (g : ℝ × (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (fun z => g (reflZ k z)) p (volume.restrict (reflZ k ⁻¹' Ω)) =
      eLpNorm g p (volume.restrict Ω) := by
  have he := measurableEmbedding_reflZ k
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_reflZ k) he Ω
  rw [← hp.map_eq, he.eLpNorm_map_measure]
  rfl

theorem memLp_comp_reflZ_iff (k : Fin d) (Ω : Set (ℝ × (Fin d → ℝ))) {E : Type*}
    [NormedAddCommGroup E] {g : ℝ × (Fin d → ℝ) → E} {p : ℝ≥0∞} :
    MemLp (fun z => g (reflZ k z)) p (volume.restrict (reflZ k ⁻¹' Ω)) ↔
      MemLp g p (volume.restrict Ω) := by
  have he := measurableEmbedding_reflZ k
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_reflZ k) he Ω
  rw [← hp.map_eq]
  exact (he.memLp_map_measure_iff).symm

/-! ### `W^{1,2}_p` under the reflection -/

/-- Chain rule along the coordinate line through `z` in direction `j`, for `g ∘ σ_k`. -/
theorem hasDerivAt_comp_reflZ (k j : Fin d) {g : ℝ × (Fin d → ℝ) → ℂ} {g' : ℂ}
    {z : ℝ × (Fin d → ℝ)}
    (h : HasDerivAt (fun s : ℝ => g ((reflZ k z).1, Function.update (reflZ k z).2 j s)) g'
      ((reflZ k z).2 j)) :
    HasDerivAt (fun s : ℝ => g (reflZ k (z.1, Function.update z.2 j s))) (sgnK k j * g')
      (z.2 j) := by
  by_cases hj : j = k
  · subst hj
    have hneg : HasDerivAt (fun s : ℝ => -s) (-1) (z.2 j) := hasDerivAt_neg _
    have h' : HasDerivAt (fun s : ℝ => g ((reflZ j z).1, Function.update (reflZ j z).2 j s)) g'
        (-(z.2 j)) := by
      simpa [reflZ] using h
    have hc := h'.scomp (z.2 j) hneg
    have heq : (fun s : ℝ => g (reflZ j (z.1, Function.update z.2 j s))) =
        (fun s => g ((reflZ j z).1, Function.update (reflZ j z).2 j s)) ∘ fun s : ℝ => -s := by
      funext s; simp [reflZ, reflK_update_self]
    rw [heq]
    convert hc using 1
    simp [sgnK]
  · have heq : (fun s : ℝ => g (reflZ k (z.1, Function.update z.2 j s))) =
        fun s => g ((reflZ k z).1, Function.update (reflZ k z).2 j s) := by
      funext s; simp [reflZ, reflK_update_of_ne hj]
    rw [heq]
    simpa [sgnK, hj, reflZ, reflK_apply_of_ne hj] using h

theorem IsBddContExtendsToClosure.comp_reflZ {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g) (k : Fin d) (c : ℂ) :
    IsBddContExtendsToClosure (reflZ k ⁻¹' Ω) (fun z => c * g (reflZ k z)) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGe⟩ := hg
  have hc := continuous_reflZ k
  have hcl : closure (reflZ k ⁻¹' Ω) = reflZ k ⁻¹' closure Ω :=
    ((reflZHomeo k).preimage_closure Ω).symm
  refine ⟨⟨‖c‖ * C, fun z hz => ?_⟩,
    continuousOn_const.mul (hgc.comp hc.continuousOn fun z hz => hz),
    fun z => c * G (reflZ k z), ?_, fun z hz => by simp [hGe hz]⟩
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hC _ hz) (norm_nonneg c)
  · rw [hcl]
    exact continuousOn_const.mul (hGc.comp hc.continuousOn fun z hz => hz)

theorem IsC12BarWitness.comp_reflZ {Ω : Set (ℝ × (Fin d → ℝ))} {v vt : ℝ × (Fin d → ℝ) → ℂ}
    {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ} {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsC12BarWitness Ω v vt vx vxx) (k : Fin d) :
    IsC12BarWitness (reflZ k ⁻¹' Ω) (fun z => v (reflZ k z)) (fun z => vt (reflZ k z))
      (fun i z => sgnK k i * vx i (reflZ k z))
      (fun i j z => sgnK k i * sgnK k j * vxx i j (reflZ k z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  refine ⟨fun z hz => h1 (reflZ k z) hz, fun i z hz => hasDerivAt_comp_reflZ k i (h2 i _ hz),
    fun i j z hz => ?_, by simpa using IsBddContExtendsToClosure.comp_reflZ h4 k 1,
    by simpa using IsBddContExtendsToClosure.comp_reflZ h5 k 1,
    fun i => IsBddContExtendsToClosure.comp_reflZ (h6 i) k _,
    fun i j => IsBddContExtendsToClosure.comp_reflZ (h7 i j) k _⟩
  have := (hasDerivAt_comp_reflZ k j (h3 i j _ hz)).const_mul (sgnK k i)
  simpa only [mul_assoc] using this

/-- **Reflection in `W^{1,2}_p`.** If `u ∈ W^{1,2}_p(Ω)` then `u ∘ σ_k ∈ W^{1,2}_p(σ_k⁻¹ Ω)`
with Sobolev derivatives `u_t ∘ σ_k`, `s_i (D_i u) ∘ σ_k`, `s_i s_j (D_{ij} u) ∘ σ_k`. -/
theorem IsW12pSobolev.comp_reflZ {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (k : Fin d) :
    IsW12pSobolev p (reflZ k ⁻¹' Ω) (fun z => u (reflZ k z)) (fun z => ut (reflZ k z))
      (fun i z => sgnK k i * ux i (reflZ k z))
      (fun i j z => sgnK k i * sgnK k j * uxx i j (reflZ k z)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  have hm : ∀ (c : ℂ) (g : ℝ × (Fin d → ℝ) → ℂ), MemLp g p (volume.restrict Ω) →
      MemLp (fun z => c * g (reflZ k z)) p (volume.restrict (reflZ k ⁻¹' Ω)) := fun c g hg =>
    ((memLp_comp_reflZ_iff k Ω).2 hg).const_mul c
  have hm1 : ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p (volume.restrict Ω) →
      MemLp (fun z => g (reflZ k z)) p (volume.restrict (reflZ k ⁻¹' Ω)) := fun g hg =>
    (memLp_comp_reflZ_iff k Ω).2 hg
  have ht : ∀ (c : ℂ) (g : ℕ → ℝ × (Fin d → ℝ) → ℂ) (G : ℝ × (Fin d → ℝ) → ℂ),
      Tendsto (fun n => eLpNorm (g n - G) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => c * g n (reflZ k z)) - fun z => c * G (reflZ k z)) p
        (volume.restrict (reflZ k ⁻¹' Ω))) atTop (𝓝 0) := fun c g G h => by
    have h' : Tendsto (fun n => ‖c‖ₑ * eLpNorm (g n - G) p (volume.restrict Ω)) atTop
        (𝓝 0) := by
      simpa using ENNReal.Tendsto.const_mul h (Or.inr eNorm_ne_top)
    refine h'.congr fun n => ?_
    have he : ((fun z => c * g n (reflZ k z)) - fun z => c * G (reflZ k z)) =
        c • fun z => (g n - G) (reflZ k z) := by
      funext z; simp [mul_sub]
    rw [he, eLpNorm_const_smul, eLpNorm_comp_reflZ]
  have ht1 : ∀ (g : ℕ → ℝ × (Fin d → ℝ) → ℂ) (G : ℝ × (Fin d → ℝ) → ℂ),
      Tendsto (fun n => eLpNorm (g n - G) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => g n (reflZ k z)) - fun z => G (reflZ k z)) p
        (volume.restrict (reflZ k ⁻¹' Ω))) atTop (𝓝 0) := fun g G h => by
    simpa using ht 1 g G h
  have ht2 : ∀ (c c' : ℂ) (g : ℕ → ℝ × (Fin d → ℝ) → ℂ) (G : ℝ × (Fin d → ℝ) → ℂ),
      Tendsto (fun n => eLpNorm (g n - G) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => c * c' * g n (reflZ k z)) -
        fun z => c * c' * G (reflZ k z)) p
        (volume.restrict (reflZ k ⁻¹' Ω))) atTop (𝓝 0) := fun c c' g G h => ht (c * c') g G h
  exact ⟨hm1 _ hu1, hm1 _ hu2, fun i => hm _ _ (hu3 i), fun i j => hm _ _ (hu4 i j),
    fun n z => v n (reflZ k z), fun n z => vt n (reflZ k z),
    fun n i z => sgnK k i * vx n i (reflZ k z),
    fun n i j z => sgnK k i * sgnK k j * vxx n i j (reflZ k z),
    fun n => IsC12BarWitness.comp_reflZ (hv n) k,
    fun n => ⟨hm1 _ (hvL n).1, hm1 _ (hvL n).2.1, fun i => hm _ _ ((hvL n).2.2.1 i),
      fun i j => hm _ _ ((hvL n).2.2.2 i j)⟩, ht1 _ _ hc1, ht1 _ _ hc2,
    fun i => ht _ _ _ (hc3 i), fun i j => ht2 _ _ _ _ (hc4 i j)⟩

/-- `W^{1,2}_p(Ω)` depends only on the a.e. class of `u` in `Ω`. -/
theorem IsW12pSobolev.congr_ae {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))}
    {u u' ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (h : u =ᵐ[volume.restrict Ω] u') : IsW12pSobolev p Ω u' ut ux uxx := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  exact ⟨MemLp.ae_eq h hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL,
    hc1.congr fun n => eLpNorm_congr_ae (EventuallyEq.rfl.sub h), hc2, hc3, hc4⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann

end
