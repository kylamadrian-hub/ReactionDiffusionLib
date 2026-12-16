/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Doubling
public import ReactionDiffusionLib.Krylov.Ch04_Parabolic.Theorem4_3_8

/-!
# The parabolic Neumann problem in a half-space cylinder (model case `a^{kj} = 0`, `j ≠ k`)

Our own result (not a book statement), the first half-space model of the parabolic oblique
problem. Let `a = a(t)` be a Chapter 4 coefficient of Krylov (GSM 96, p. 93, `IsCh4Coeff`) with
`a^{kj}(t) = a^{jk}(t) = 0` for `j ≠ k`, let `p ∈ (1, ∞)`, `λ > 0`, `T ∈ [−∞, ∞)`, and let
`Q = {(t, x) : t > T, x^k > 0}` (`neumannCyl k T`). Then for every `f ∈ L_p(Q)` the Neumann problem
`u_t + a^{ij} D_{ij} u − λ u = f` in `Q`, `D_k u = 0` on `{x^k = 0}`, has a unique solution, and
`‖u_t‖_{L_p(Q)} + ‖u_xx‖_{L_p(Q)} + λ‖u‖_{L_p(Q)} ≤ N ‖u_t + a^{ij} D_{ij} u − λ u‖_{L_p(Q)}` with
the constant `N` of Krylov, Theorem 4.3.8 (i) (`halfSpaceNeumann_of_krylov`).

## Encoding of the boundary condition

A function `u` on `Q` is identified with its even extension across `{x^k = 0}`; the problem is
posed for functions `u` on `ℝ^{d+1}_T` with `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` (Krylov, Definition 2.2.1)
and `u ∘ σ_k = u` a.e. (`σ_k` reflects `x^k`). This is the parabolic form of the treatment of
the Neumann condition in Krylov, Theorem 9.3.2 and its proof (pp. 191–192): there the condition
is `D_k v ∈ W̊^1_p(ℝ^d_+)`, i.e. `D_k v = 0` on the boundary in the trace sense, and the problem is
reduced to the whole space by even reflection (using Exercises 8.1.4 and 8.2.5).
The equivalence of this encoding with a trace formulation is not formalized here. The
restriction of a solution to `Q` lies in `W^{1,2}_p(Q)` (`isW12pSobolev_neumannCyl`).
Uniqueness is uniqueness within the class of even functions, and the estimate is for every
member of this class.

## Proof

Even reflection: since `a^{kj} = 0` for `j ≠ k`, the operator commutes
with `σ_k` (`modelOp_reflect`). For an even `u` the Sobolev derivatives are even/odd a.e.
(`ae_sym_of_even`, by uniqueness of Sobolev derivatives), so all quantities in Krylov's estimate
(7) on `ℝ^{d+1}_T` have `|g ∘ σ_k| = |g|` a.e., and their `L_p(ℝ^{d+1}_T)` norms are `2^{1/p}`
times the `L_p(Q)` norms (`eLpNorm_halfSpace_eq`); hence (7) on `Q` with the same `N`. Existence:
solve on `ℝ^{d+1}_T` with the even extension of `f`; the reflected solution solves the same
equation, so it is even by uniqueness.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

theorem coeff_mul_sgnK {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    {k : Fin d} (hak : ∀ t j, j ≠ k → a t k j = 0) (t : ℝ) (i j : Fin d) :
    (a t i j : ℂ) * (sgnK k i * sgnK k j) = a t i j := by
  by_cases hi : i = k <;> by_cases hj : j = k
  · simp [sgnK, hi, hj]
  · rw [hi, hak t j hj]; simp
  · rw [hj, ha.2.1 t i k, hak t i hi]; simp
  · simp [sgnK, hi, hj]

/-- The operator `a^{ij}(t) D_{ij}` commutes with the reflection `σ_k` when `a^{kj} = 0`,
`j ≠ k`. -/
theorem modelOp_reflect {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    {k : Fin d} (hak : ∀ t j, j ≠ k → a t k j = 0)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp a (fun i j z => sgnK k i * sgnK k j * uxx i j (reflZ k z)) z =
      modelOp a uxx (reflZ k z) := by
  unfold modelOp
  simp only [reflZ_fst]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, coeff_mul_sgnK ha hak]

theorem modelOp_sub' (a : ℝ → Matrix (Fin d) (Fin d) ℝ)
    (v w : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) :
    modelOp a (v - w) z = modelOp a v z - modelOp a w z := by
  simp [modelOp, mul_sub, Finset.sum_sub_distrib]

theorem aestronglyMeasurable_modelOp' {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {T : WithBot ℝ} {v : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : ∀ i j, AEStronglyMeasurable (v i j) (volume.restrict (halfSpace d T))) :
    AEStronglyMeasurable (modelOp a v) (volume.restrict (halfSpace d T)) := by
  have haz : ∀ i j, AEMeasurable (fun z : ℝ × (Fin d → ℝ) => a z.1 i j)
      (volume.restrict (halfSpace d T)) := by
    intro i j
    rw [volume_restrict_halfSpace]
    exact ((ha.1 i j).mono_measure Measure.restrict_le_self).comp_fst
  unfold modelOp
  exact Finset.aestronglyMeasurable_fun_sum _ fun i _ =>
    Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
      (Complex.measurable_ofReal.comp_aemeasurable (haz i j)).aestronglyMeasurable.mul (hv i j)

theorem aestronglyMeasurable_hessNorm' {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {v : Fin d → Fin d → X → ℂ} (hv : ∀ i j, AEStronglyMeasurable (v i j) μ) :
    AEStronglyMeasurable (hessNorm v) μ :=
  Real.continuous_sqrt.comp_aestronglyMeasurable (Finset.aestronglyMeasurable_fun_sum _
    fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ => ((hv i j).norm.pow 2))

/-- For `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` even in `x^k`, `u_t` is even and `D_{ij} u` has parity
`s_i s_j` (a.e.), by uniqueness of Sobolev derivatives. -/
theorem ae_sym_of_even {p : ℝ≥0∞} (hp : 1 ≤ p) (k : Fin d) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (he : (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u) :
    (fun z => ut (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] ut ∧
      ∀ i j, (fun z => sgnK k i * sgnK k j * uxx i j (reflZ k z)) =ᵐ[volume.restrict
        (halfSpace d T)] uxx i j := by
  have h1 := IsW12pSobolev.comp_reflZ hu k
  rw [preimage_reflZ_halfSpace] at h1
  have h2 := IsW12pSobolev.congr_ae h1 he
  obtain ⟨ht, -, hxx⟩ := IsW12pSobolev.ae_eq hp (isOpen_halfSpace d T) h2 hu
  exact ⟨ht, hxx⟩

/-- The residual `u_t + a^{ij} D_{ij} u − λu` of an even `u` is even (a.e.). -/
theorem ae_resid_even {p : ℝ≥0∞} (hp : 1 ≤ p) {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {k : Fin d} (hak : ∀ t j, j ≠ k → a t k j = 0) (lam : ℝ)
    {T : WithBot ℝ} {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (he : (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u) :
    ∀ᵐ z ∂volume.restrict (halfSpace d T),
      modelOp a uxx (reflZ k z) + ut (reflZ k z) - (lam : ℂ) * u (reflZ k z) =
        modelOp a uxx z + ut z - (lam : ℂ) * u z := by
  obtain ⟨ht, hxx⟩ := ae_sym_of_even hp k hu he
  have hxx' : ∀ᵐ z ∂volume.restrict (halfSpace d T),
      ∀ i j, sgnK k i * sgnK k j * uxx i j (reflZ k z) = uxx i j z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => hxx i j
  filter_upwards [ht, hxx', he] with z hz1 hz2 hz3
  rw [← modelOp_reflect ha hak]
  rw [hz1, hz3]
  congr 2
  unfold modelOp
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [hz2]

/-- **Estimate (7) on the half-space cylinder `Q`** for even `u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, with
the constant `N` of the estimate (7) on `ℝ^{d+1}_T`. -/
theorem estimate_even {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) {κ : ℝ}
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {k : Fin d}
    (hak : ∀ t j, j ≠ k → a t k j = 0) (lam : ℝ) (T : WithBot ℝ) {N : ℝ≥0}
    (hN : ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
      eLpNorm ut p (volume.restrict (halfSpace d T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
        (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (halfSpace d T)))
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (he : (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u) :
    eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
      (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k T)) := by
  have hp1 : 1 ≤ p := hp.le
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  obtain ⟨ht, hxx⟩ := ae_sym_of_even hp1 k hu he
  have hxx' : ∀ᵐ z ∂volume.restrict (halfSpace d T),
      ∀ i j, sgnK k i * sgnK k j * uxx i j (reflZ k z) = uxx i j z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => hxx i j
  have hmxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict (halfSpace d T)) :=
    fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable
  have e1 := eLpNorm_halfSpace_eq k T hp0 hpt hu.2.1.aestronglyMeasurable
    (ht.mono fun z hz => congrArg _ hz)
  have e2 := eLpNorm_halfSpace_eq k T hp0 hpt (aestronglyMeasurable_hessNorm' hmxx)
    (hxx'.mono fun z hz => by
      refine congrArg _ ?_
      unfold hessNorm
      congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [← hz i j, norm_mul, norm_mul, norm_sgnK, norm_sgnK, one_mul, one_mul])
  have e3 := eLpNorm_halfSpace_eq k T hp0 hpt hu.1.aestronglyMeasurable
    (he.mono fun z hz => congrArg _ hz)
  have e4 := eLpNorm_halfSpace_eq k T hp0 hpt
    (g := fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z)
    (((aestronglyMeasurable_modelOp' ha hmxx).add hu.2.1.aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul hu.1.aestronglyMeasurable))
    ((ae_resid_even hp1 ha hak lam hu he).mono fun z hz => congrArg _ hz)
  have h := hN u ut ux uxx hu
  rw [e1, e2, e3, e4] at h
  have hc0 : (2 : ℝ≥0∞) ^ (1 / p.toReal) ≠ 0 := (ENNReal.rpow_pos (by norm_num) (by norm_num)).ne'
  have hct : (2 : ℝ≥0∞) ^ (1 / p.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (by norm_num)
  rw [← ENNReal.mul_le_mul_iff_right hc0 hct]
  calc _ = _ := by ring
    _ ≤ _ := h
    _ = _ := by ring

/-- Restriction: `u ∈ W^{1,2}_p(Ω)` implies `u ∈ W^{1,2}_p(Ω')` for `Ω' ⊆ Ω`. -/
theorem isW12pSobolev_mono {p : ℝ≥0∞} {Ω Ω' : Set (ℝ × (Fin d → ℝ))}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} (hu : IsW12pSobolev p Ω u ut ux uxx)
    (hs : Ω' ⊆ Ω) : IsW12pSobolev p Ω' u ut ux uxx := by
  obtain ⟨h1, h2, h3, h4, v, vt, vx, vxx, hv, hvL, c1, c2, c3, c4⟩ := hu
  have hle : volume.restrict Ω' ≤ volume.restrict Ω := Measure.restrict_mono hs le_rfl
  have sq : ∀ {F : ℕ → ℝ × (Fin d → ℝ) → ℂ},
      Tendsto (fun n => eLpNorm (F n) p (volume.restrict Ω)) atTop (𝓝 0) →
      Tendsto (fun n => eLpNorm (F n) p (volume.restrict Ω')) atTop (𝓝 0) := fun h =>
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le)
      fun _ => eLpNorm_mono_measure _ hle
  have hb : ∀ {g : ℝ × (Fin d → ℝ) → ℂ}, IsBddContExtendsToClosure Ω g →
      IsBddContExtendsToClosure Ω' g := fun h => by
    obtain ⟨⟨C, hC⟩, hc, G, hG, hGe⟩ := h
    exact ⟨⟨C, fun z hz => hC z (hs hz)⟩, hc.mono hs, G, hG.mono (closure_mono hs), hGe.mono hs⟩
  refine ⟨h1.mono_measure hle, h2.mono_measure hle, fun i => (h3 i).mono_measure hle,
    fun i j => (h4 i j).mono_measure hle, v, vt, vx, vxx, fun n => ?_,
    fun n => ⟨(hvL n).1.mono_measure hle, (hvL n).2.1.mono_measure hle,
      fun i => ((hvL n).2.2.1 i).mono_measure hle,
      fun i j => ((hvL n).2.2.2 i j).mono_measure hle⟩, sq c1, sq c2, fun i => sq (c3 i),
    fun i j => sq (c4 i j)⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hv n
  exact ⟨fun z hz => g1 z (hs hz), fun i z hz => g2 i z (hs hz),
    fun i j z hz => g3 i j z (hs hz), hb g4, hb g5, fun i => hb (g6 i), fun i j => hb (g7 i j)⟩

/-- The solutions of `HalfSpaceNeumannW12p` restrict to `W^{1,2}_p(Q)`. -/
theorem isW12pSobolev_neumannCyl {p : ℝ≥0∞} (k : Fin d) (T : WithBot ℝ)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx) :
    IsW12pSobolev p (neumannCyl k T) u ut ux uxx :=
  isW12pSobolev_mono hu (neumannCyl_subset k T)

/-- The conclusion of the half-space Neumann theorem for given `p`, `k`, `a`, `λ`, `T` and
constant `N`, with `Q = {(t, x) : t > T, x^k > 0}`: (i) for every `f ∈ L_p(Q)` there is
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, even in `x^k` (a.e.), with `u_t + a^{ij} D_{ij} u − λu = f` a.e. in
`Q`, unique a.e. in `Q` among such functions; (ii) every `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` even in `x^k`
satisfies `‖u_t‖ + ‖u_xx‖ + λ‖u‖ ≤ N ‖u_t + a^{ij} D_{ij} u − λu‖` (norms in `L_p(Q)`). -/
def HalfSpaceNeumannW12p (p : ℝ≥0∞) (k : Fin d) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ)
    (T : WithBot ℝ) (N : ℝ≥0) : Prop :=
  (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (neumannCyl k T)) →
    ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
      (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u ∧
      (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
        modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
      ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
        (fun z => u' (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u' →
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
          modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
        u' =ᵐ[volume.restrict (neumannCyl k T)] u) ∧
  ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
    (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u →
    eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
      (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k T))

/-- **The half-space Neumann problem from Krylov 4.3.8 (i), with the same constant.** If `N`
is a constant for which the conclusion of Krylov, Theorem 4.3.8 (i) holds (for all Chapter 4
coefficients `a`, all `λ > 0`, all `T`), then `HalfSpaceNeumannW12p p k a λ T N` holds for every
Chapter 4 coefficient `a` with `a^{kj} = 0` (`j ≠ k`), every `λ > 0` and every `T`. -/
theorem halfSpaceNeumann_of_krylov {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) {κ : ℝ} (k : Fin d)
    {N : ℝ≥0}
    (hN : ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (halfSpace d T)) →
          ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
            (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
              modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
            ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
              (∀ᵐ z ∂(volume.restrict (halfSpace d T)),
                modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
              u' =ᵐ[volume.restrict (halfSpace d T)] u) ∧
        ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
          eLpNorm ut p (volume.restrict (halfSpace d T)) +
              eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
              ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
            (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
              (volume.restrict (halfSpace d T)))
    (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (ha : IsCh4Coeff κ a)
    (hak : ∀ t j, j ≠ k → a t k j = 0) (lam : ℝ) (hlam : 0 < lam) (T : WithBot ℝ) :
    HalfSpaceNeumannW12p p k a lam T N := by
  obtain ⟨hex, hest⟩ := hN a ha lam hlam T
  refine ⟨fun f hf => ?_, fun u ut ux uxx hu he => estimate_even hp hp' ha hak lam T hest hu he⟩
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ, F =
      (neumannCyl k T).indicator f + (neumannCylNeg k T).indicator (fun z => f (reflZ k z)) :=
    ⟨_, rfl⟩
  have hFσ : ∀ z, F (reflZ k z) = F z := by
    intro z
    have h1 : reflZ k z ∈ neumannCyl k T ↔ z ∈ neumannCylNeg k T := by
      rw [← mem_preimage, preimage_reflZ_neumannCyl]
    have h2 : reflZ k z ∈ neumannCylNeg k T ↔ z ∈ neumannCyl k T := by
      rw [← mem_preimage, preimage_reflZ_neumannCylNeg]
    rw [hFdef, Pi.add_apply, Pi.add_apply, indicator_apply, indicator_apply, indicator_apply,
      indicator_apply]
    simp only [h1, h2, reflZ_reflZ]
    exact add_comm _ _
  have hFQ : ∀ z ∈ neumannCyl k T, F z = f z := fun z hz => by
    have hn : z ∉ neumannCylNeg k T := fun h =>
      Set.disjoint_left.1 (disjoint_neumannCyl k T) hz h
    simp [hFdef, indicator_of_mem hz, indicator_of_notMem hn]
  have hF : MemLp F p (volume.restrict (halfSpace d T)) := by
    rw [hFdef]
    refine MemLp.add ?_ ?_
    · rw [memLp_indicator_iff_restrict (measurableSet_neumannCyl k T).nullMeasurableSet,
        Measure.restrict_restrict (measurableSet_neumannCyl k T),
        inter_eq_left.2 (neumannCyl_subset k T)]
      exact hf
    · rw [memLp_indicator_iff_restrict (measurableSet_neumannCylNeg k T).nullMeasurableSet,
        Measure.restrict_restrict (measurableSet_neumannCylNeg k T),
        inter_eq_left.2 (neumannCylNeg_subset k T), ← preimage_reflZ_neumannCyl k T]
      exact (memLp_comp_reflZ_iff k _).2 hf
  obtain ⟨u, ut, ux, uxx, hu, hR, huniq⟩ := hex F hF
  have hσ := IsW12pSobolev.comp_reflZ hu k
  rw [preimage_reflZ_halfSpace] at hσ
  have he : (fun z => u (reflZ k z)) =ᵐ[volume.restrict (halfSpace d T)] u := by
    refine huniq _ _ _ _ hσ ?_
    filter_upwards [ae_comp_reflZ k T hR] with z hz
    rw [modelOp_reflect ha hak, hz, hFσ]
  have hfu : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
      modelOp a uxx z + ut z - (lam : ℂ) * u z = f z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T) hR,
      ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz hzQ
    rw [hz, hFQ z hzQ]
  refine ⟨u, ut, ux, uxx, hu, he, hfu, fun u' ut' ux' uxx' hu' he' hf' => ?_⟩
  have hE := estimate_even hp hp' ha hak lam T hest (hu'.sub hu) (he'.sub he)
  have h0 : eLpNorm (fun z => modelOp a (uxx' - uxx) z + (ut' - ut) z - (lam : ℂ) * (u' - u) z)
      p (volume.restrict (neumannCyl k T)) = 0 := by
    rw [eLpNorm_eq_zero_iff hp0]
    filter_upwards [hfu, hf'] with z h1 h2
    simp only [Pi.sub_apply, modelOp_sub', Pi.zero_apply]
    rw [← sub_eq_zero.2 (h2.trans h1.symm)]
    ring
  rw [h0, mul_zero, nonpos_iff_eq_zero, add_eq_zero, mul_eq_zero] at hE
  have h3 := hE.2.resolve_left (by simpa using hlam)
  rw [eLpNorm_eq_zero_iff hp0] at h3
  filter_upwards [h3] with z hz
  simpa [sub_eq_zero] using hz

/-- **Parabolic Neumann problem in the half-space cylinder (model case).** Let `p ∈ (1, ∞)`,
`κ ∈ (0, 1)` and `k : Fin d`. There is `N` (the constant of Krylov, Theorem 4.3.8 (i), which
depends only on `d, κ, p`; the statement lets it depend on `k` as well) such that for every
Chapter 4 coefficient `a` with `a^{kj} = a^{jk} = 0` for `j ≠ k`,
every `λ > 0` and `T ∈ [−∞, ∞)`, the conclusion `HalfSpaceNeumannW12p p k a λ T N` holds: unique
solvability of `u_t + a^{ij} D_{ij} u − λu = f` in `Q = {t > T, x^k > 0}` with `D_k u = 0` on
`{x^k = 0}` (encoded by evenness of `u` in `x^k`), and the estimate (7) on `Q`. -/
theorem halfSpaceNeumann_W12p (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin d) :
    ∃ N : ℝ≥0, ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      (∀ t j, j ≠ k → a t k j = 0) → ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        HalfSpaceNeumannW12p p k a lam T N := by
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 d hκ hp hp').1
  exact ⟨N, fun a ha hak lam hlam T => halfSpaceNeumann_of_krylov hp hp' k hN a ha hak lam hlam T⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann

end
