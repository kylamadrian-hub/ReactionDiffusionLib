/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.PartialDeriv
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Reflection
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pBasic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Instances.Matrix

/-!
# Linear changes of the space variables in `W^{1,2}_p`

For an invertible real matrix `M` (inverse `N`) let `Φ_M(t, x) = (t, M x)` (`linX M`). This
file proves:

* `Φ_M` is a homeomorphism; if `|det M| = 1` it preserves Lebesgue measure on `ℝ × ℝ^d`
  (`measurePreserving_linX`);
* `IsC12BarWitness.comp_linX`: the class `C^{1,2}(Ω̄)` (Krylov, p. 46) is stable under `Φ_M`
  for open `Ω`, with the chain rule `D_j (v ∘ Φ_M) = ∑_i M^{ij} (D_i v) ∘ Φ_M`,
  `D_m D_j (v ∘ Φ_M) = ∑_{i,n} M^{ij} M^{nm} (D_n D_i v) ∘ Φ_M` (the coordinate partials of the
  witnesses are upgraded to directional derivatives by `hasDerivAt_comp_mulVec`);
* `IsW12pSobolev.comp_linX`: if `u ∈ W^{1,2}_p(Ω)` (Krylov, Definition 2.2.1), `Ω` open and
  `Φ_M` measure preserving, then `u ∘ Φ_M ∈ W^{1,2}_p(Φ_M⁻¹ Ω)` with the Sobolev derivatives
  given by the same chain rule.

The reflection `σ_k` of `HalfSpaceNeumann.Reflection` is the special case `M = diag(±1)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `Φ_M(t, x) = (t, M x)`. -/
def linX (M : Matrix (Fin d) (Fin d) ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) :=
  (z.1, M.mulVec z.2)

@[simp] theorem linX_fst (M : Matrix (Fin d) (Fin d) ℝ) (z : ℝ × (Fin d → ℝ)) :
    (linX M z).1 = z.1 := rfl

@[simp] theorem linX_snd (M : Matrix (Fin d) (Fin d) ℝ) (z : ℝ × (Fin d → ℝ)) :
    (linX M z).2 = M.mulVec z.2 := rfl

theorem linX_linX (M N : Matrix (Fin d) (Fin d) ℝ) (z : ℝ × (Fin d → ℝ)) :
    linX N (linX M z) = linX (N * M) z := by
  simp [linX, Matrix.mulVec_mulVec]

theorem continuous_linX (M : Matrix (Fin d) (Fin d) ℝ) : Continuous (linX M) :=
  continuous_fst.prodMk (continuous_const.matrix_mulVec continuous_snd)

/-- `Φ_M` as a homeomorphism, `N = M⁻¹`. -/
def linXHomeo (M N : Matrix (Fin d) (Fin d) ℝ) (hMN : M * N = 1) (hNM : N * M = 1) :
    ℝ × (Fin d → ℝ) ≃ₜ ℝ × (Fin d → ℝ) where
  toFun := linX M
  invFun := linX N
  left_inv z := by simp [hNM, linX]
  right_inv z := by simp [hMN, linX]
  continuous_toFun := continuous_linX M
  continuous_invFun := continuous_linX N

theorem measurableEmbedding_linX {M N : Matrix (Fin d) (Fin d) ℝ} (hMN : M * N = 1)
    (hNM : N * M = 1) : MeasurableEmbedding (linX M) :=
  (linXHomeo M N hMN hNM).toMeasurableEquiv.measurableEmbedding

/-- A matrix with `|det M| = 1` preserves Lebesgue measure on `ℝ^d`. -/
theorem measurePreserving_mulVec {M : Matrix (Fin d) (Fin d) ℝ} (hM : |M.det| = 1) :
    MeasurePreserving M.mulVec (volume : Measure (Fin d → ℝ)) volume := by
  have hdet : M.det ≠ 0 := by
    intro h; rw [h, abs_zero] at hM; exact zero_ne_one hM
  refine ⟨(Matrix.toLin' M).continuous_of_finiteDimensional.measurable, ?_⟩
  have h := Real.map_matrix_volume_pi_eq_smul_volume_pi hdet
  rw [abs_inv, hM, inv_one, ENNReal.ofReal_one, one_smul] at h
  exact h

theorem measurePreserving_linX {M : Matrix (Fin d) (Fin d) ℝ} (hM : |M.det| = 1) :
    MeasurePreserving (linX M) (volume : Measure (ℝ × (Fin d → ℝ))) volume :=
  (MeasurePreserving.id (volume : Measure ℝ)).prod (measurePreserving_mulVec hM)

section Measure

variable {M N : Matrix (Fin d) (Fin d) ℝ} (hMN : M * N = 1) (hNM : N * M = 1)
  (hM : |M.det| = 1)
include hMN hNM hM

/-- `‖g ∘ Φ_M‖_{L_p(Φ_M⁻¹ Ω)} = ‖g‖_{L_p(Ω)}` for `|det M| = 1`. -/
theorem eLpNorm_comp_linX (Ω : Set (ℝ × (Fin d → ℝ))) {E : Type*} [NormedAddCommGroup E]
    (g : ℝ × (Fin d → ℝ) → E) (p : ℝ≥0∞) :
    eLpNorm (fun z => g (linX M z)) p (volume.restrict (linX M ⁻¹' Ω)) =
      eLpNorm g p (volume.restrict Ω) := by
  have he := measurableEmbedding_linX hMN hNM
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_linX hM) he Ω
  rw [← hp.map_eq, he.eLpNorm_map_measure]
  rfl

theorem memLp_comp_linX_iff (Ω : Set (ℝ × (Fin d → ℝ))) {E : Type*} [NormedAddCommGroup E]
    {g : ℝ × (Fin d → ℝ) → E} {p : ℝ≥0∞} :
    MemLp (fun z => g (linX M z)) p (volume.restrict (linX M ⁻¹' Ω)) ↔
      MemLp g p (volume.restrict Ω) := by
  have he := measurableEmbedding_linX hMN hNM
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_linX hM) he Ω
  rw [← hp.map_eq]
  exact (he.memLp_map_measure_iff).symm

/-- Composition with `Φ_M` preserves a.e. statements in `Ω` (pulled back to `Φ_M⁻¹ Ω`). -/
theorem ae_comp_linX (Ω : Set (ℝ × (Fin d → ℝ))) {P : ℝ × (Fin d → ℝ) → Prop}
    (h : ∀ᵐ z ∂volume.restrict Ω, P z) :
    ∀ᵐ z ∂volume.restrict (linX M ⁻¹' Ω), P (linX M z) := by
  have hp := MeasurePreserving.restrict_preimage_emb (measurePreserving_linX hM)
    (measurableEmbedding_linX hMN hNM) Ω
  exact hp.quasiMeasurePreserving.ae h

end Measure

/-! ### Finite linear combinations -/

theorem IsBddContExtendsToClosure.comp_homeo {Ω : Set (ℝ × (Fin d → ℝ))}
    {g : ℝ × (Fin d → ℝ) → ℂ} (hg : IsBddContExtendsToClosure Ω g)
    (e : ℝ × (Fin d → ℝ) ≃ₜ ℝ × (Fin d → ℝ)) :
    IsBddContExtendsToClosure (e ⁻¹' Ω) (fun z => g (e z)) := by
  obtain ⟨⟨C, hC⟩, hgc, G, hGc, hGe⟩ := hg
  have hcl : closure (e ⁻¹' Ω) = e ⁻¹' closure Ω := (e.preimage_closure Ω).symm
  refine ⟨⟨C, fun z hz => hC _ hz⟩, hgc.comp e.continuous.continuousOn fun z hz => hz,
    fun z => G (e z), ?_, fun z hz => hGe hz⟩
  rw [hcl]
  exact hGc.comp e.continuous.continuousOn fun z hz => hz

theorem IsBddContExtendsToClosure.sum_mul {Ω : Set (ℝ × (Fin d → ℝ))} {ι : Type*}
    (s : Finset ι) (c : ι → ℂ) {g : ι → ℝ × (Fin d → ℝ) → ℂ}
    (hg : ∀ i ∈ s, IsBddContExtendsToClosure Ω (g i)) :
    IsBddContExtendsToClosure Ω (fun z => ∑ i ∈ s, c i * g i z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    convert IsBddContExtendsToClosure.zero Ω using 1
    funext z; simp
  | insert a s ha ih =>
    have h := ((hg a (Finset.mem_insert_self a s)).const_smul (c a)).add
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))
    convert h using 1
    funext z; simp [Finset.sum_insert ha]

theorem memLp_sum_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) {g : ι → X → ℂ} (hg : ∀ i ∈ s, MemLp (g i) p μ) :
    MemLp (fun z => ∑ i ∈ s, c i * g i z) p μ :=
  memLp_finsetSum s fun i hi => (hg i hi).const_mul (c i)

theorem tendsto_eLpNorm_sum_mul {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    {ι : Type*} (s : Finset ι) (c : ι → ℂ) {f : ℕ → ι → X → ℂ} {F : ι → X → ℂ}
    (hf : ∀ i ∈ s, Tendsto (fun n => eLpNorm (f n i - F i) p μ) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm ((fun z => ∑ i ∈ s, c i * f n i z) -
      fun z => ∑ i ∈ s, c i * F i z) p μ) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have h := tendsto_eLpNorm_add_sub_add
      (tendsto_eLpNorm_smul_sub_smul (hf a (Finset.mem_insert_self a s)) (c a))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine h.congr fun n => ?_
    congr 1
    funext z
    simp [Finset.sum_insert ha]

/-! ### `C^{1,2}(Ω̄)` and `W^{1,2}_p` under `Φ_M` -/

/-- **`C^{1,2}(Ω̄)` under a linear change of the space variables** (`Ω` open). -/
theorem IsC12BarWitness.comp_linX {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hv : IsC12BarWitness Ω v vt vx vxx)
    {M N : Matrix (Fin d) (Fin d) ℝ} (hMN : M * N = 1) (hNM : N * M = 1) :
    IsC12BarWitness (linX M ⁻¹' Ω) (fun z => v (linX M z)) (fun z => vt (linX M z))
      (fun j z => ∑ i, (M i j : ℂ) * vx i (linX M z))
      (fun j m z => ∑ i, (M i j : ℂ) * ∑ n, (M n m : ℂ) * vxx i n (linX M z)) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hv
  set e := linXHomeo M N hMN hNM
  have hpre : linX M ⁻¹' Ω = e ⁻¹' Ω := rfl
  refine ⟨fun z hz => h1 _ hz, fun j z hz => ?_, fun j m z hz => ?_, ?_, ?_, fun j => ?_,
    fun j m => ?_⟩
  · exact hasDerivAt_comp_mulVec hΩ h2 (fun i => (h6 i).2.1) M hz j
  · refine HasDerivAt.fun_sum fun i _ => HasDerivAt.const_mul (M i j : ℂ) ?_
    exact hasDerivAt_comp_mulVec hΩ (h3 i) (fun n => (h7 i n).2.1) M hz m
  · rw [hpre]; exact IsBddContExtendsToClosure.comp_homeo h4 e
  · rw [hpre]; exact IsBddContExtendsToClosure.comp_homeo h5 e
  · rw [hpre]
    exact IsBddContExtendsToClosure.sum_mul _ _ fun i _ =>
      IsBddContExtendsToClosure.comp_homeo (h6 i) e
  · rw [hpre]
    exact IsBddContExtendsToClosure.sum_mul _ _ fun i _ =>
      IsBddContExtendsToClosure.sum_mul _ _ fun n _ =>
        IsBddContExtendsToClosure.comp_homeo (h7 i n) e

/-- **`W^{1,2}_p` under a linear change of the space variables.** If `Ω` is open,
`u ∈ W^{1,2}_p(Ω)` and `M` is invertible with `|det M| = 1`, then
`u ∘ Φ_M ∈ W^{1,2}_p(Φ_M⁻¹ Ω)` with Sobolev derivatives `u_t ∘ Φ_M`,
`D_j (u ∘ Φ_M) = ∑_i M^{ij} (D_i u) ∘ Φ_M` and
`D_m D_j (u ∘ Φ_M) = ∑_{i,n} M^{ij} M^{nm} (D_n D_i u) ∘ Φ_M`. -/
theorem IsW12pSobolev.comp_linX {p : ℝ≥0∞} {Ω : Set (ℝ × (Fin d → ℝ))} (hΩ : IsOpen Ω)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    {M N : Matrix (Fin d) (Fin d) ℝ} (hMN : M * N = 1) (hNM : N * M = 1) (hM : |M.det| = 1) :
    IsW12pSobolev p (linX M ⁻¹' Ω) (fun z => u (linX M z)) (fun z => ut (linX M z))
      (fun j z => ∑ i, (M i j : ℂ) * ux i (linX M z))
      (fun j m z => ∑ i, (M i j : ℂ) * ∑ n, (M n m : ℂ) * uxx i n (linX M z)) := by
  obtain ⟨hu1, hu2, hu3, hu4, v, vt, vx, vxx, hv, hvL, hc1, hc2, hc3, hc4⟩ := hu
  have hm : ∀ g : ℝ × (Fin d → ℝ) → ℂ, MemLp g p (volume.restrict Ω) →
      MemLp (fun z => g (linX M z)) p (volume.restrict (linX M ⁻¹' Ω)) := fun g hg =>
    (memLp_comp_linX_iff hMN hNM hM Ω).2 hg
  have ht : ∀ (g : ℕ → ℝ × (Fin d → ℝ) → ℂ) (G : ℝ × (Fin d → ℝ) → ℂ),
      Tendsto (fun n => eLpNorm (g n - G) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm ((fun z => g n (linX M z)) - fun z => G (linX M z)) p
        (volume.restrict (linX M ⁻¹' Ω))) atTop (𝓝 0) := fun g G h => by
    refine h.congr fun n => ?_
    rw [← eLpNorm_comp_linX hMN hNM hM Ω]
    rfl
  refine ⟨hm _ hu1, hm _ hu2, fun j => memLp_sum_mul _ _ fun i _ => hm _ (hu3 i),
    fun j m => memLp_sum_mul _ _ fun i _ => memLp_sum_mul _ _ fun n _ => hm _ (hu4 i n),
    fun n z => v n (linX M z), fun n z => vt n (linX M z),
    fun n j z => ∑ i, (M i j : ℂ) * vx n i (linX M z),
    fun n j m z => ∑ i, (M i j : ℂ) * ∑ k, (M k m : ℂ) * vxx n i k (linX M z),
    fun n => IsC12BarWitness.comp_linX hΩ (hv n) hMN hNM,
    fun n => ⟨hm _ (hvL n).1, hm _ (hvL n).2.1,
      fun j => memLp_sum_mul _ _ fun i _ => hm _ ((hvL n).2.2.1 i),
      fun j m => memLp_sum_mul _ _ fun i _ => memLp_sum_mul _ _ fun k _ =>
        hm _ ((hvL n).2.2.2 i k)⟩,
    ht _ _ hc1, ht _ _ hc2, fun j => ?_, fun j m => ?_⟩
  · exact tendsto_eLpNorm_sum_mul (f := fun n i z => vx n i (linX M z))
      (F := fun i z => ux i (linX M z)) _ _ fun i _ => ht _ _ (hc3 i)
  · refine tendsto_eLpNorm_sum_mul
      (f := fun n i z => ∑ k, (M k m : ℂ) * vxx n i k (linX M z))
      (F := fun i z => ∑ k, (M k m : ℂ) * uxx i k (linX M z)) _ _ fun i _ => ?_
    exact tendsto_eLpNorm_sum_mul (f := fun n k z => vxx n i k (linX M z))
      (F := fun k z => uxx i k (linX M z)) _ _ fun k _ => ht _ _ (hc4 i k)

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
