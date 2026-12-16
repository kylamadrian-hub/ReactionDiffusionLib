/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceOblique.ObliqueReflection
public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceNeumann.Neumann

/-!
# The parabolic oblique problem in a half-space cylinder: constant conormal direction

Our own result (not a book statement), the second half-space model of the parabolic oblique
problem (after the Neumann model `HalfSpaceNeumann`). Let `k : Fin d`,
`ℓ ∈ ℝ^d` a **constant** vector with `ℓ^k ≠ 0` (no sign condition), and let `a = a(t)` be a
Chapter 4 coefficient of Krylov (GSM 96, p. 93, `IsCh4Coeff`: measurable in `t`, symmetric,
`κ`-elliptic) such that for every `t` the vector `a(t) e_k` is parallel to `ℓ`
(`IsConormalDir (a t) k ℓ`: `a^{jk}(t) ℓ^k = a^{kk}(t) ℓ^j`). Let `p ∈ (1, ∞)`, `λ > 0`,
`T ∈ [−∞, ∞)` and `Q = {(t, x) : t > T, x^k > 0}` (`neumannCyl k T`). Then for every
`f ∈ L_p(Q)` the oblique problem `u_t + a^{ij} D_{ij} u − λu = f` in `Q`, `D_ℓ u = 0` on
`{x^k = 0}`, has a unique solution, and
`‖u_t‖_{L_p(Q)} + ‖u_xx‖_{L_p(Q)} + λ‖u‖_{L_p(Q)} ≤ 2N ‖u_t + a^{ij} D_{ij} u − λu‖_{L_p(Q)}`
with `N` the constant of Krylov, Theorem 4.3.8 (i) (`halfSpaceConormal_of_krylov`,
`halfSpaceConormal_W12p`).

## Scope

The hypothesis on `a` says that `ℓ` is a (constant) multiple of the conormal `a(t) e_k`, i.e.
the ratios `a^{jk}(t)/a^{kk}(t) = ℓ^j/ℓ^k` do not depend on `t`; call this hypothesis (S)
(it holds for constant `a` with `ℓ = a e_k`, for
`a = α(t) A` with `A` constant and `ℓ = A e_k`, and for `a^{jk} ≡ 0`, `ℓ = e_k`, the Neumann case
of `HalfSpaceNeumann`). For a given `a`, it fixes the direction of `ℓ`. **Not covered:** a
constant direction `ℓ` that is not conormal (a proof could go through a lift of the boundary
data, the Dirichlet problem for `D_ℓ u` and a slice estimate), even for constant `a`; no linear
change of variables preserving the half-space reduces that case to this one (the relation
`a e_k ∥ ℓ` is invariant under such maps). Also not covered: inhomogeneous boundary data
`D_ℓ u = g`, and coefficients without (S).

## Encoding of the boundary condition

As in `HalfSpaceNeumann`, a function `u` on `Q` is identified with its extension to
`ℝ^{d+1}_T` invariant under the oblique reflection `R_ℓ x = x − (2x^k/ℓ^k) ℓ`
(`obliqueRefl k ℓ`): the problem is posed for `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` (Krylov,
Definition 2.2.1) with `u ∘ Φ = u` a.e., `Φ(t, x) = (t, R_ℓ x)`. Since `R_ℓ ℓ = −ℓ` and `R_ℓ`
fixes `{x^k = 0}`, `D_ℓ (u ∘ Φ) = −(D_ℓ u) ∘ Φ`, so `D_ℓ u` is odd under `Φ`: this is the
oblique analogue of "even extension ⇔ `D_k u = 0` on the boundary" (Krylov, Theorem 9.3.2 and
its proof, pp. 191–192, for `ℓ = e_k`). For `ℓ = e_k` it is the evenness encoding of
`HalfSpaceNeumann`. The equivalence with a trace formulation (`D_ℓ u ∈ W̊^{0,1}_p(Q)`) is not
formalized here. Uniqueness is uniqueness within the class of `Φ`-invariant functions, and the
estimate is for every member of this class.

## Proof

`Φ` is a measure-preserving linear involution exchanging `Q` with its mirror image
(`ObliqueReflection`), `W^{1,2}_p` is stable under it with the chain rule (`LinearChange`), and
`R_ℓ a R_ℓᵀ = a` (`obliqueRefl_conj`), so `a^{ij} D_{ij}` commutes with `Φ`
(`modelOp_hessComp`). For an invariant `u`, the residual `u_t + a^{ij}D_{ij}u − λu` is
invariant (`ae_resid_inv`), so its `L_p(ℝ^{d+1}_T)` norm is `2^{1/p}` times its `L_p(Q)` norm,
while the left side of Krylov's estimate (7) only decreases on restriction to `Q`; hence (7) on
`Q` with `2^{1/p} N ≤ 2N`. Existence: solve on `ℝ^{d+1}_T` with the `Φ`-invariant extension of
`f`; `u ∘ Φ` solves the same equation, so `u` is invariant by uniqueness.
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

open MeasureTheory Filter Topology Set ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The second derivatives of `u ∘ Φ_M`: `∑_{i,n} M^{ij} M^{nm} (D_n D_i u) ∘ Φ_M`. -/
noncomputable def hessComp (M : Matrix (Fin d) (Fin d) ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ :=
  fun j m z => ∑ i, (M i j : ℂ) * ∑ n, (M n m : ℂ) * uxx i n (linX M z)

/-- `a^{jm} D_{jm} (u ∘ Φ_M) = (a^{in} D_{in} u) ∘ Φ_M` when `M a Mᵀ = a`. -/
theorem modelOp_hessComp (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ))
    (hconj : ∀ i n, ∑ j, ∑ m, M i j * a z.1 j m * M n m = a z.1 i n) :
    modelOp a (hessComp M uxx) z = modelOp a uxx (linX M z) := by
  set G : Fin d → Fin d → Fin d → Fin d → ℂ := fun j m i n =>
    ((M i j * a z.1 j m * M n m : ℝ) : ℂ) * uxx i n (linX M z) with hG
  unfold modelOp hessComp
  simp only [linX_fst]
  calc ∑ j, ∑ m, (a z.1 j m : ℂ) * ∑ i, (M i j : ℂ) * ∑ n, (M n m : ℂ) * uxx i n (linX M z)
      = ∑ j, ∑ m, ∑ i, ∑ n, G j m i n := by
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [hG]
        push_cast
        ring
    _ = ∑ j, ∑ i, ∑ m, ∑ n, G j m i n :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ m, ∑ n, G j m i n := Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ n, ∑ m, G j m i n :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ n, ∑ j, ∑ m, G j m i n :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i, ∑ n, (a z.1 i n : ℂ) * uxx i n (linX M z) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
        rw [← hconj i n, hG]
        push_cast
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_mul]

/-! ### Doubling under the oblique reflection -/

section Doubling

variable {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
include hℓ

/-- Doubling of integrals of `Φ`-invariant functions over `ℝ^{d+1}_T`. -/
theorem lintegral_halfSpace_eq_two_mul_obl (T : WithBot ℝ) {F : ℝ × (Fin d → ℝ) → ℝ≥0∞}
    (hF : ∀ᵐ z ∂volume.restrict (halfSpace d T), F (linX (obliqueRefl k ℓ) z) = F z) :
    ∫⁻ z in halfSpace d T, F z = 2 * ∫⁻ z in neumannCyl k T, F z := by
  rw [restrict_halfSpace_eq k T, lintegral_add_measure, two_mul]
  congr 1
  have h1 : ∫⁻ z in neumannCylNeg k T, F z =
      ∫⁻ z in neumannCylNeg k T, F (linX (obliqueRefl k ℓ) z) :=
    lintegral_congr_ae ((ae_restrict_of_ae_restrict_of_subset (neumannCylNeg_subset k T)
      hF).mono fun z hz => hz.symm)
  rw [h1, ← preimage_obliqueRefl_neumannCyl hℓ T]
  exact (measurePreserving_linX (abs_det_obliqueRefl hℓ)).setLIntegral_comp_preimage_emb
    (measurableEmbedding_linX (obliqueRefl_mul_self hℓ) (obliqueRefl_mul_self hℓ)) F
    (neumannCyl k T)

/-- `‖g‖_{L_p(ℝ^{d+1}_T)} = 2^{1/p} ‖g‖_{L_p(Q)}` for `|g ∘ Φ| = |g|` a.e. -/
theorem eLpNorm_halfSpace_eq_obl (T : WithBot ℝ) {E : Type*} [NormedAddCommGroup E]
    {g : ℝ × (Fin d → ℝ) → E} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ∞)
    (hg : AEStronglyMeasurable g (volume.restrict (halfSpace d T)))
    (hs : ∀ᵐ z ∂volume.restrict (halfSpace d T),
      ‖g (linX (obliqueRefl k ℓ) z)‖ₑ = ‖g z‖ₑ) :
    eLpNorm g p (volume.restrict (halfSpace d T)) =
      2 ^ (1 / p.toReal) * eLpNorm g p (volume.restrict (neumannCyl k T)) := by
  have hgQ : AEStronglyMeasurable g (volume.restrict (neumannCyl k T)) :=
    hg.mono_measure (Measure.restrict_mono (neumannCyl_subset k T) le_rfl)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hg,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hgQ,
    lintegral_halfSpace_eq_two_mul_obl hℓ T (F := fun z => ‖g z‖ₑ ^ p.toReal)
      (hs.mono fun z hz => by simp only [hz]),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

end Doubling

/-! ### Invariant functions -/

/-- For `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` invariant under `Φ`, the residual
`a^{ij} D_{ij} u + u_t − λu` is invariant (a.e.). -/
theorem ae_resid_inv {p : ℝ≥0∞} (hp : 1 ≤ p) {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (ha : IsCh4Coeff κ a) {k : Fin d} {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0)
    (hc : ∀ t, IsConormalDir (a t) k ℓ) (lam : ℝ) {T : WithBot ℝ}
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (he : (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace d T)] u) :
    ∀ᵐ z ∂volume.restrict (halfSpace d T),
      modelOp a uxx (linX (obliqueRefl k ℓ) z) + ut (linX (obliqueRefl k ℓ) z) -
          (lam : ℂ) * u (linX (obliqueRefl k ℓ) z) =
        modelOp a uxx z + ut z - (lam : ℂ) * u z := by
  set M := obliqueRefl k ℓ with hM
  have h1 := IsW12pSobolev.comp_linX (isOpen_halfSpace d T) hu (obliqueRefl_mul_self hℓ)
    (obliqueRefl_mul_self hℓ) (abs_det_obliqueRefl hℓ)
  rw [preimage_obliqueRefl_halfSpace] at h1
  have h2 := HalfSpaceNeumann.IsW12pSobolev.congr_ae h1 he
  obtain ⟨ht, -, hxx⟩ := IsW12pSobolev.ae_eq hp (isOpen_halfSpace d T) h2 hu
  have hxx' : ∀ᵐ z ∂volume.restrict (halfSpace d T), ∀ i j, hessComp M uxx i j z = uxx i j z :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j => hxx i j
  filter_upwards [ht, hxx', he] with z hz1 hz2 hz3
  rw [← modelOp_hessComp a M uxx z fun i n =>
    obliqueRefl_conj hℓ (ha.2.1 z.1) (hc z.1) i n, hz1, hz3]
  congr 2
  unfold modelOp
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hz2 i j]

theorem two_rpow_inv_le_two {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) :
    (2 : ℝ≥0∞) ^ (1 / p.toReal) ≤ 2 := by
  have h1 : 1 ≤ p.toReal := by
    have := ENNReal.toReal_mono hp'.ne hp.le
    simpa using this
  calc (2 : ℝ≥0∞) ^ (1 / p.toReal) ≤ 2 ^ (1 : ℝ) :=
        ENNReal.rpow_le_rpow_of_exponent_le (by norm_num)
          ((div_le_one (by linarith)).2 h1)
    _ = 2 := ENNReal.rpow_one 2

/-- **Estimate (7) on the half-space cylinder `Q`** for `Φ`-invariant
`u ∈ W^{1,2}_p(ℝ^{d+1}_T)`, with twice the constant `N` of the estimate on `ℝ^{d+1}_T`. -/
theorem estimate_inv {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) {κ : ℝ}
    {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a) {k : Fin d} {ℓ : Fin d → ℝ}
    (hℓ : ℓ k ≠ 0) (hc : ∀ t, IsConormalDir (a t) k ℓ) (lam : ℝ) (T : WithBot ℝ) {N : ℝ≥0}
    (hN : ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
      eLpNorm ut p (volume.restrict (halfSpace d T)) +
          eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
          ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) ≤
        (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
          (volume.restrict (halfSpace d T)))
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : IsW12pSobolev p (halfSpace d T) u ut ux uxx)
    (he : (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace d T)] u) :
    eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
      ((2 * N : ℝ≥0) : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k T)) := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hpt : p ≠ ∞ := hp'.ne
  have hle : volume.restrict (neumannCyl k T) ≤ volume.restrict (halfSpace d T) :=
    Measure.restrict_mono (neumannCyl_subset k T) le_rfl
  have hmxx : ∀ i j, AEStronglyMeasurable (uxx i j) (volume.restrict (halfSpace d T)) :=
    fun i j => (hu.2.2.2.1 i j).aestronglyMeasurable
  have e4 := eLpNorm_halfSpace_eq_obl hℓ T hp0 hpt
    (g := fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z)
    (((aestronglyMeasurable_modelOp' ha hmxx).add hu.2.1.aestronglyMeasurable).sub
      (aestronglyMeasurable_const.mul hu.1.aestronglyMeasurable))
    ((ae_resid_inv hp.le ha hℓ hc lam hu he).mono fun z hz => congrArg _ hz)
  have h := hN u ut ux uxx hu
  rw [e4] at h
  calc eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T))
      ≤ eLpNorm ut p (volume.restrict (halfSpace d T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (halfSpace d T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (halfSpace d T)) := by
        gcongr
    _ ≤ _ := h
    _ ≤ (N : ℝ≥0∞) * (2 * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k T))) := by
        gcongr
        exact two_rpow_inv_le_two hp hp'
    _ = _ := by push_cast; ring

/-- The conclusion of the half-space conormal theorem for given `p`, `k`, `ℓ`, `a`, `λ`, `T`
and constant `N`, with `Q = {(t, x) : t > T, x^k > 0}` and `Φ(t, x) = (t, R_ℓ x)`: (i) for every
`f ∈ L_p(Q)` there is `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` with `u ∘ Φ = u` a.e. and
`u_t + a^{ij} D_{ij} u − λu = f` a.e. in `Q`, unique a.e. in `Q` among such functions; (ii)
every `u ∈ W^{1,2}_p(ℝ^{d+1}_T)` with `u ∘ Φ = u` a.e. satisfies
`‖u_t‖ + ‖u_xx‖ + λ‖u‖ ≤ N ‖u_t + a^{ij} D_{ij} u − λu‖` (norms in `L_p(Q)`). -/
def HalfSpaceConormalW12p (p : ℝ≥0∞) (k : Fin d) (ℓ : Fin d → ℝ)
    (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (lam : ℝ) (T : WithBot ℝ) (N : ℝ≥0) : Prop :=
  (∀ f : ℝ × (Fin d → ℝ) → ℂ, MemLp f p (volume.restrict (neumannCyl k T)) →
    ∃ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx ∧
      (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace d T)] u ∧
      (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
        modelOp a uxx z + ut z - (lam : ℂ) * u z = f z) ∧
      ∀ u' ut' ux' uxx', IsW12pSobolev p (halfSpace d T) u' ut' ux' uxx' →
        (fun z => u' (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace d T)] u' →
        (∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
          modelOp a uxx' z + ut' z - (lam : ℂ) * u' z = f z) →
        u' =ᵐ[volume.restrict (neumannCyl k T)] u) ∧
  ∀ u ut ux uxx, IsW12pSobolev p (halfSpace d T) u ut ux uxx →
    (fun z => u (linX (obliqueRefl k ℓ) z)) =ᵐ[volume.restrict (halfSpace d T)] u →
    eLpNorm ut p (volume.restrict (neumannCyl k T)) +
        eLpNorm (hessNorm uxx) p (volume.restrict (neumannCyl k T)) +
        ENNReal.ofReal lam * eLpNorm u p (volume.restrict (neumannCyl k T)) ≤
      (N : ℝ≥0∞) * eLpNorm (fun z => modelOp a uxx z + ut z - (lam : ℂ) * u z) p
        (volume.restrict (neumannCyl k T))

/-- **The half-space conormal problem from Krylov 4.3.8 (i), with twice the constant.** If `N`
is a constant for which the conclusion of Krylov, Theorem 4.3.8 (i) holds (for all Chapter 4
coefficients `a`, all `λ > 0`, all `T`), then `HalfSpaceConormalW12p p k ℓ a λ T (2N)` holds for
every `ℓ` with `ℓ^k ≠ 0`, every Chapter 4 coefficient `a` with `a(t) e_k ∥ ℓ` for all `t`, every
`λ > 0` and every `T`. -/
theorem halfSpaceConormal_of_krylov {p : ℝ≥0∞} (hp : 1 < p) (hp' : p < ∞) {κ : ℝ} (k : Fin d)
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
    {ℓ : Fin d → ℝ} (hℓ : ℓ k ≠ 0) (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (ha : IsCh4Coeff κ a)
    (hc : ∀ t, IsConormalDir (a t) k ℓ) (lam : ℝ) (hlam : 0 < lam) (T : WithBot ℝ) :
    HalfSpaceConormalW12p p k ℓ a lam T (2 * N) := by
  obtain ⟨hex, hest⟩ := hN a ha lam hlam T
  refine ⟨fun f hf => ?_,
    fun u ut ux uxx hu he => estimate_inv hp hp' ha hℓ hc lam T hest hu he⟩
  classical
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp).ne'
  set Φ := linX (obliqueRefl k ℓ) with hΦ
  have hRR := obliqueRefl_mul_self hℓ
  have hdet := abs_det_obliqueRefl hℓ
  obtain ⟨F, hFdef⟩ : ∃ F : ℝ × (Fin d → ℝ) → ℂ, F =
      (neumannCyl k T).indicator f + (neumannCylNeg k T).indicator (fun z => f (Φ z)) :=
    ⟨_, rfl⟩
  have hFσ : ∀ z, F (Φ z) = F z := by
    intro z
    have h1 : Φ z ∈ neumannCyl k T ↔ z ∈ neumannCylNeg k T := by
      rw [← mem_preimage, hΦ, preimage_obliqueRefl_neumannCyl hℓ]
    have h2 : Φ z ∈ neumannCylNeg k T ↔ z ∈ neumannCyl k T := by
      rw [← mem_preimage, hΦ, preimage_obliqueRefl_neumannCylNeg hℓ]
    rw [hFdef, Pi.add_apply, Pi.add_apply, indicator_apply, indicator_apply, indicator_apply,
      indicator_apply]
    have hΦΦ : ∀ w, Φ (Φ w) = w := linX_obliqueRefl_linX_obliqueRefl hℓ
    simp only [h1, h2, hΦΦ]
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
        inter_eq_left.2 (neumannCylNeg_subset k T), ← preimage_obliqueRefl_neumannCyl hℓ T]
      exact (memLp_comp_linX_iff hRR hRR hdet _).2 hf
  obtain ⟨u, ut, ux, uxx, hu, hR, huniq⟩ := hex F hF
  have hσ := IsW12pSobolev.comp_linX (isOpen_halfSpace d T) hu hRR hRR hdet
  rw [preimage_obliqueRefl_halfSpace] at hσ
  have he : (fun z => u (Φ z)) =ᵐ[volume.restrict (halfSpace d T)] u := by
    refine huniq _ _ _ _ hσ ?_
    have hR' := ae_comp_linX hRR hRR hdet (halfSpace d T) hR
    rw [preimage_obliqueRefl_halfSpace] at hR'
    filter_upwards [hR'] with z hz
    have hm := modelOp_hessComp a (obliqueRefl k ℓ) uxx z fun i n =>
      obliqueRefl_conj hℓ (ha.2.1 z.1) (hc z.1) i n
    unfold hessComp at hm
    rw [hm, ← hΦ, hz, hFσ]
  have hfu : ∀ᵐ z ∂(volume.restrict (neumannCyl k T)),
      modelOp a uxx z + ut z - (lam : ℂ) * u z = f z := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (neumannCyl_subset k T) hR,
      ae_restrict_mem (measurableSet_neumannCyl k T)] with z hz hzQ
    rw [hz, hFQ z hzQ]
  refine ⟨u, ut, ux, uxx, hu, he, hfu, fun u' ut' ux' uxx' hu' he' hf' => ?_⟩
  have hE := estimate_inv hp hp' ha hℓ hc lam T hest (hu'.sub hu) (he'.sub he)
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

/-- **Parabolic oblique problem in the half-space cylinder, constant conormal direction (model
case).** Let `p ∈ (1, ∞)`, `κ ∈ (0, 1)` and `k : Fin d`. There is `N` (twice the constant of
Krylov, Theorem 4.3.8 (i); it depends only on `d, κ, p`) such that for every constant `ℓ ∈ ℝ^d`
with `ℓ^k ≠ 0`, every Chapter 4 coefficient `a` with `a(t) e_k ∥ ℓ` for all `t`
(`a^{jk}(t) ℓ^k = a^{kk}(t) ℓ^j`), every `λ > 0` and every `T ∈ [−∞, ∞)`, the conclusion
`HalfSpaceConormalW12p p k ℓ a λ T N` holds: unique solvability of
`u_t + a^{ij} D_{ij} u − λu = f` in `Q = {t > T, x^k > 0}` with `D_ℓ u = 0` on `{x^k = 0}`
(encoded by invariance of `u` under the oblique reflection `R_ℓ`), and the estimate (7) on `Q`.
`N` does not depend on `ℓ`, `a` or `λ`. -/
theorem halfSpaceConormal_W12p (d : ℕ) {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) {p : ℝ≥0∞} (hp : 1 < p)
    (hp' : p < ∞) (k : Fin d) :
    ∃ N : ℝ≥0, ∀ ℓ : Fin d → ℝ, ℓ k ≠ 0 → ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      (∀ t, IsConormalDir (a t) k ℓ) → ∀ lam : ℝ, 0 < lam → ∀ T : WithBot ℝ,
        HalfSpaceConormalW12p p k ℓ a lam T N := by
  obtain ⟨N, hN⟩ := (krylov_thm_4_3_8 d hκ hp hp').1
  exact ⟨2 * N, fun ℓ hℓ a ha hc lam hlam T =>
    halfSpaceConormal_of_krylov hp hp' k hN hℓ a ha hc lam hlam T⟩

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceOblique

end
