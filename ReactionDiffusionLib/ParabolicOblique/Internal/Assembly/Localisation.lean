/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Theorem2_2_12
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.Estimate.TransportFreezing

/-!
# Localisation of the four-term norm

`ℓ^p` localisation by a countable family of cut-offs, localising the four-term norm, and
summing localised estimates.

Sections, in dependency order (each keeps its own docstring, `open`s and
`variable`s):

* `ℓ^p` localisation by a countable family of cut-offs
* Localising the four-term norm
* Summing localised estimates and absorbing

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008.
-/

/-!
## `ℓ^p` localisation by a countable family of cut-offs

Localisation of the bounded-domain estimate (time cut-offs `ϑ_j`, `j ∈ ℤ`, times spatial
cut-offs `η_k`): for `0 < p < ∞`, a countable family `η_j` of real functions and `F` with values
in a normed space,
* `eLpNorm_rpow_le_tsum_of_one_le` (covering inequality): if `Σ_j |η_j|^p ≥ 1` a.e., then
  `‖F‖_p^p ≤ Σ_j ‖η_j F‖_p^p`;
* `tsum_eLpNorm_rpow_le_of_le` (bounded overlap): if `Σ_j |η_j|^p ≤ M` a.e. (e.g. `0 ≤ η_j ≤ 1`
  with at most `M` overlapping supports), then `Σ_j ‖η_j F‖_p^p ≤ M ‖F‖_p^p`.
Both are stated with `p`-th powers in `ℝ≥0∞`, so no finiteness hypothesis is needed (an
infinite right-hand side makes the inequality trivial).

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] {ι : Type*} [Countable ι] {p : ℝ≥0∞}

omit [NormedSpace ℝ E] in
/-- `‖f‖_p^p = ∫ ‖f‖^p` for `0 < p < ∞` and `f` a.e. strongly measurable. -/
theorem eLpNorm_rpow_eq_lintegral (hp0 : p ≠ 0) (hp : p ≠ ∞) {f : α → E}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ z, ‖f z‖ₑ ^ p.toReal ∂μ := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp hf, one_div, ENNReal.rpow_inv_rpow hq]

theorem eNorm_smul_rpow (q : ℝ) (hq : 0 ≤ q) (c : ℝ) (x : E) :
    ‖c • x‖ₑ ^ q = ‖c‖ₑ ^ q * ‖x‖ₑ ^ q := by
  rw [eNorm_smul, ENNReal.mul_rpow_of_nonneg _ _ hq]

/-- The integrals `∫ ‖η_j F‖^p` summed over `j`. -/
theorem tsum_eLpNorm_rpow_eq (hp0 : p ≠ 0) (hp : p ≠ ∞) {F : α → E} {η : ι → α → ℝ}
    (hF : AEStronglyMeasurable F μ) (hη : ∀ j, AEStronglyMeasurable (η j) μ) :
    ∑' j, eLpNorm (fun z => η j z • F z) p μ ^ p.toReal =
      ∫⁻ z, (∑' j, ‖η j z‖ₑ ^ p.toReal) * ‖F z‖ₑ ^ p.toReal ∂μ := by
  have hq : 0 ≤ p.toReal := ENNReal.toReal_nonneg
  have hm : ∀ j, AEMeasurable (fun z => ‖η j z‖ₑ ^ p.toReal * ‖F z‖ₑ ^ p.toReal) μ := fun j =>
    (((hη j).eNorm.pow_const _).mul (hF.eNorm.pow_const _))
  simp_rw [← ENNReal.tsum_mul_right]
  rw [lintegral_tsum hm]
  refine tsum_congr fun j => ?_
  rw [eLpNorm_rpow_eq_lintegral hp0 hp (f := fun z => η j z • F z) ((hη j).smul hF)]
  simp_rw [eNorm_smul_rpow _ hq]

/-- **Covering inequality.** If `Σ_j |η_j|^p ≥ 1` a.e., then `‖F‖_p^p ≤ Σ_j ‖η_j F‖_p^p`. -/
theorem eLpNorm_rpow_le_tsum_of_one_le (hp0 : p ≠ 0) (hp : p ≠ ∞) {F : α → E}
    {η : ι → α → ℝ} (hF : AEStronglyMeasurable F μ) (hη : ∀ j, AEStronglyMeasurable (η j) μ)
    (hcov : ∀ᵐ z ∂μ, 1 ≤ ∑' j, ‖η j z‖ₑ ^ p.toReal) :
    eLpNorm F p μ ^ p.toReal ≤ ∑' j, eLpNorm (fun z => η j z • F z) p μ ^ p.toReal := by
  rw [tsum_eLpNorm_rpow_eq hp0 hp hF hη, eLpNorm_rpow_eq_lintegral hp0 hp hF]
  refine lintegral_mono_ae (hcov.mono fun z hz => ?_)
  calc ‖F z‖ₑ ^ p.toReal = 1 * ‖F z‖ₑ ^ p.toReal := (one_mul _).symm
    _ ≤ _ := mul_le_mul_left hz _

/-- **Bounded overlap.** If `Σ_j |η_j|^p ≤ M` a.e., then `Σ_j ‖η_j F‖_p^p ≤ M ‖F‖_p^p`. -/
theorem tsum_eLpNorm_rpow_le_of_le (hp0 : p ≠ 0) (hp : p ≠ ∞) {F : α → E} {η : ι → α → ℝ}
    (hF : AEStronglyMeasurable F μ) (hη : ∀ j, AEStronglyMeasurable (η j) μ) {M : ℝ≥0∞}
    (hover : ∀ᵐ z ∂μ, ∑' j, ‖η j z‖ₑ ^ p.toReal ≤ M) :
    ∑' j, eLpNorm (fun z => η j z • F z) p μ ^ p.toReal ≤ M * eLpNorm F p μ ^ p.toReal := by
  rw [tsum_eLpNorm_rpow_eq hp0 hp hF hη, eLpNorm_rpow_eq_lintegral hp0 hp hF,
    ← lintegral_const_mul'' M (hF.eNorm.pow_const _)]
  exact lintegral_mono_ae (hover.mono fun z hz => mul_le_mul_left hz _)

/-- Non-vacuity of the covering and bounded-overlap inequalities: two copies of the cut-off
`1/2^{1/p}` cover (`Σ = 1`) with overlap `M = 1`, so both inequalities hold and combine to an
equality. -/
theorem tsum_eLpNorm_rpow_half_witness (hp0 : p ≠ 0) (hp : p ≠ ∞) {F : α → E}
    (hF : AEStronglyMeasurable F μ) :
    eLpNorm F p μ ^ p.toReal ≤
        ∑' _ : Fin 2, eLpNorm (fun z => (2 : ℝ)⁻¹ ^ p.toReal⁻¹ • F z) p μ ^ p.toReal ∧
      ∑' _ : Fin 2, eLpNorm (fun z => (2 : ℝ)⁻¹ ^ p.toReal⁻¹ • F z) p μ ^ p.toReal ≤
        1 * eLpNorm F p μ ^ p.toReal := by
  have hq : p.toReal ≠ 0 := (ENNReal.toReal_pos hp0 hp).ne'
  have hc : ‖((2 : ℝ)⁻¹ ^ p.toReal⁻¹ : ℝ)‖ₑ ^ p.toReal = 2⁻¹ := by
    rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
      ← Real.rpow_mul (by norm_num), inv_mul_cancel₀ hq, Real.rpow_one,
      ENNReal.ofReal_inv_of_pos (by norm_num)]
    simp
  have hsum : ∑' _ : Fin 2, ‖((2 : ℝ)⁻¹ ^ p.toReal⁻¹ : ℝ)‖ₑ ^ p.toReal = 1 := by
    rw [tsum_fintype, hc, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  exact ⟨eLpNorm_rpow_le_tsum_of_one_le (η := fun (_ : Fin 2) (_ : α) => (2 : ℝ)⁻¹ ^ p.toReal⁻¹)
      hp0 hp hF (fun _ => aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ =>
        hsum.ge),
    tsum_eLpNorm_rpow_le_of_le (η := fun (_ : Fin 2) (_ : α) => (2 : ℝ)⁻¹ ^ p.toReal⁻¹)
      hp0 hp hF (fun _ => aestronglyMeasurable_const) (Filter.Eventually.of_forall fun _ =>
        hsum.le)⟩

/-- `Σ_j (A_j + B_j)^q ≤ 2^{q-1} (Σ_j A_j^q + Σ_j B_j^q)` for `q ≥ 1`. -/
theorem tsum_add_rpow_le {ι : Type*} {q : ℝ} (hq : 1 ≤ q) (A B : ι → ℝ≥0∞) :
    ∑' j, (A j + B j) ^ q ≤ (2 : ℝ≥0∞) ^ (q - 1) * (∑' j, A j ^ q + ∑' j, B j ^ q) := by
  rw [← tsum_add, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun j => ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Localising the four-term norm

Let `η_j` (`j` in a countable set) be real cut-offs with `Σ_j |η_j|^p ≥ 1` a.e. on `Ω`, given
together with functions `η_{j,t}`, `η_{j,x}`, `η_{j,xx}` (in the application, their
derivatives). For `u` with derivatives `u_t, D u, D² u`, form the Leibniz expressions of
`η_j u` and the commutator norm
`Comm_j = ‖u η_{j,t}‖ + ‖|D u ⊗ D η_j + D η_j ⊗ D u + u D² η_j|‖ + √λ ‖u |Dη_j|‖`
(`locComm`). Then (`wNormH_rpow_le_tsum`), with `q = p` and
`‖v‖_{W,λ} = ‖v_t‖ + ‖D²v‖ + √λ‖Dv‖ + λ‖v‖` (`wNormH`):
`‖u‖_{W,λ}^q ≤ 4^q Σ_j (‖η_j u‖_{W,λ} + Comm_j)^q`.

This is the localisation hypothesis of `rpow_le_of_sum_pieces`. Each of the four terms is
localised by the covering inequality `eLpNorm_rpow_le_tsum_of_one_le`; the multiplier `η_j`
is moved inside the derivatives at the cost of the commutator.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open MeasureTheory Filter Set ReactionDiffusionLib.Krylov
open scoped ENNReal NNReal

variable {d : ℕ}

/-! ### Pointwise algebra of the norms -/

theorem hessNorm_sub_le' {X : Type*} (v w : Fin d → Fin d → X → ℂ) (z : X) :
    hessNorm (fun i k z => v i k z - w i k z) z ≤ hessNorm v z + hessNorm w z := by
  rw [hessNorm_eq_norm, hessNorm_eq_norm, hessNorm_eq_norm]
  exact (norm_sub_le _ _).trans_eq' (by congr 1)

theorem gradNorm_sub_le' {X : Type*} (v w : Fin d → X → ℂ) (z : X) :
    gradNorm (fun i z => v i z - w i z) z ≤ gradNorm v z + gradNorm w z := by
  rw [gradNorm_eq_norm_toLp, gradNorm_eq_norm_toLp, gradNorm_eq_norm_toLp]
  exact (norm_sub_le _ _).trans_eq' (by congr 1)

theorem hessNorm_mul_real {X : Type*} (v : Fin d → Fin d → X → ℂ) (c : X → ℝ) (z : X) :
    hessNorm (fun i k z => v i k z * (c z : ℂ)) z = |c z| * hessNorm v z := by
  have e : ∑ i, ∑ k, ‖v i k z * (c z : ℂ)‖ ^ 2 = (∑ i, ∑ k, ‖v i k z‖ ^ 2) * c z ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_mul]
  rw [hessNorm, hessNorm, e, Real.sqrt_mul (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_sq_eq_abs, mul_comm]

theorem gradNorm_mul_real {X : Type*} (v : Fin d → X → ℂ) (c : X → ℝ) (z : X) :
    gradNorm (fun i z => v i z * (c z : ℂ)) z = |c z| * gradNorm v z := by
  have e : ∑ i, ‖v i z * (c z : ℂ)‖ ^ 2 = (∑ i, ‖v i z‖ ^ 2) * c z ^ 2 := by
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Finset.sum_mul]
  rw [gradNorm, gradNorm, e, Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    Real.sqrt_sq_eq_abs, mul_comm]

/-- The commutator norm of the localisation by `η` (derivative functions `ηt`, `ηx`, `ηxx`). -/
noncomputable def locComm (p : ℝ≥0∞) (Ω : Set (ℝ × (Fin d → ℝ))) (lam : ℝ)
    (u : ℝ × (Fin d → ℝ) → ℂ) (ux : Fin d → ℝ × (Fin d → ℝ) → ℂ) (ηt : ℝ × (Fin d → ℝ) → ℝ)
    (ηx : Fin d → ℝ × (Fin d → ℝ) → ℝ) (ηxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ) : ℝ≥0∞ :=
  eLpNorm (fun z => u z * (ηt z : ℂ)) p (volume.restrict Ω) +
    eLpNorm (hessNorm fun i k z => ux i z * (ηx k z : ℂ) +
      (ux k z * (ηx i z : ℂ) + u z * (ηxx i k z : ℂ))) p (volume.restrict Ω) +
    ENNReal.ofReal (Real.sqrt lam) *
      eLpNorm (gradNorm fun i z => u z * (ηx i z : ℂ)) p (volume.restrict Ω)

/-- `A^q ≤ S ⇒ A ≤ S^{1/q}`. -/
theorem le_rpow_inv_of_rpow_le {q : ℝ} (hq : 0 < q) {A S : ℝ≥0∞} (h : A ^ q ≤ S) :
    A ≤ S ^ (1 / q) := by
  calc A = (A ^ q) ^ (1 / q) := by
        rw [← ENNReal.rpow_mul, mul_one_div_cancel hq.ne', ENNReal.rpow_one]
    _ ≤ S ^ (1 / q) := ENNReal.rpow_le_rpow h (by positivity)

/-- **Localisation of the four-term norm.** -/
theorem wNormH_rpow_le_tsum {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞)
    {Ω : Set (ℝ × (Fin d → ℝ))} {ι : Type*} [Countable ι] (lam : ℝ)
    (η ηt : ι → ℝ × (Fin d → ℝ) → ℝ) (ηx : ι → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (ηxx : ι → Fin d → Fin d → ℝ × (Fin d → ℝ) → ℝ)
    (hη : ∀ j, AEStronglyMeasurable (η j) (volume.restrict Ω))
    (hcov : ∀ᵐ z ∂(volume.restrict Ω), 1 ≤ ∑' j, ‖η j z‖ₑ ^ p.toReal)
    {u ut : ℝ × (Fin d → ℝ) → ℂ} {ux : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {uxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hu : AEStronglyMeasurable u (volume.restrict Ω))
    (hut : AEStronglyMeasurable ut (volume.restrict Ω))
    (hux : ∀ i, AEStronglyMeasurable (ux i) (volume.restrict Ω))
    (huxx : ∀ i k, AEStronglyMeasurable (uxx i k) (volume.restrict Ω)) :
    wNormH p Ω lam u ut ux uxx ^ p.toReal ≤ 4 ^ p.toReal * ∑' j,
      (wNormH p Ω lam (fun z => u z * (η j z : ℂ))
          (fun z => ut z * (η j z : ℂ) + u z * (ηt j z : ℂ))
          (fun i z => ux i z * (η j z : ℂ) + u z * (ηx j i z : ℂ))
          (fun i k z => uxx i k z * (η j z : ℂ) + ux i z * (ηx j k z : ℂ) +
            (ux k z * (ηx j i z : ℂ) + u z * (ηxx j i k z : ℂ))) +
        locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j)) ^ p.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  set μ := volume.restrict Ω
  set W : ι → ℝ≥0∞ := fun j =>
    wNormH p Ω lam (fun z => u z * (η j z : ℂ))
          (fun z => ut z * (η j z : ℂ) + u z * (ηt j z : ℂ))
          (fun i z => ux i z * (η j z : ℂ) + u z * (ηx j i z : ℂ))
          (fun i k z => uxx i k z * (η j z : ℂ) + ux i z * (ηx j k z : ℂ) +
            (ux k z * (ηx j i z : ℂ) + u z * (ηxx j i k z : ℂ))) +
        locComm p Ω lam u ux (ηt j) (ηx j) (ηxx j)
  set S := ∑' j, W j ^ p.toReal
  -- generic: if each localised term is `≤ W j`, the global term is `≤ S^{1/q}`
  have key : ∀ (A : ℝ≥0∞) (a : ι → ℝ≥0∞), A ^ p.toReal ≤ ∑' j, a j ^ p.toReal →
      (∀ j, a j ≤ W j) → A ≤ S ^ (1 / p.toReal) := fun A a hA ha =>
    le_rpow_inv_of_rpow_le hq (hA.trans (tsum_le_tsum fun j =>
      ENNReal.rpow_le_rpow (ha j) hq.le))
  have hcov' : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {F : ℝ × (Fin d → ℝ) → E}, AEStronglyMeasurable F μ → ∀ (c : ℝ),
      (ENNReal.ofReal c * eLpNorm F p μ) ^ p.toReal ≤
        ∑' j, (ENNReal.ofReal c * eLpNorm (fun z => η j z • F z) p μ) ^ p.toReal := by
    intro E _ _ F hF c
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le]
    rw [ENNReal.tsum_mul_left]
    gcongr
    exact eLpNorm_rpow_le_tsum_of_one_le hp0 hp hF hη hcov
  have hH := aestronglyMeasurable_hessNorm huxx
  have hG := aestronglyMeasurable_gradNorm hux
  -- time derivative
  have hA : eLpNorm ut p μ ≤ S ^ (1 / p.toReal) := by
    refine key _ (fun j => eLpNorm (fun z => η j z • ut z) p μ) (by
      simpa using hcov' hut 1) fun j => ?_
    have e : (fun z => η j z • ut z) = (fun z => ut z * (η j z : ℂ) + u z * (ηt j z : ℂ)) -
        fun z => u z * (ηt j z : ℂ) := by
      funext z; simp only [Pi.sub_apply, Complex.real_smul]; ring
    rw [e]
    refine (eLpNorm_sub_le hp1).trans ?_
    simp only [W, wNormH, locComm]
    gcongr ?_ + ?_
    · exact le_add_right (le_add_right (le_add_right le_rfl))
    · exact le_add_right (le_add_right le_rfl)
  -- second derivatives
  have hB : eLpNorm (hessNorm uxx) p μ ≤ S ^ (1 / p.toReal) := by
    refine key _ (fun j => eLpNorm (fun z => η j z • hessNorm uxx z) p μ) (by
      simpa using hcov' hH 1) fun j => ?_
    have hpt : ∀ z, ‖η j z • hessNorm uxx z‖ ≤
        hessNorm (fun i k z => uxx i k z * (η j z : ℂ) + ux i z * (ηx j k z : ℂ) +
          (ux k z * (ηx j i z : ℂ) + u z * (ηxx j i k z : ℂ))) z +
        hessNorm (fun i k z => ux i z * (ηx j k z : ℂ) +
          (ux k z * (ηx j i z : ℂ) + u z * (ηxx j i k z : ℂ))) z := fun z => by
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hessNorm_nonneg _ _),
        ← hessNorm_mul_real uxx (η j) z]
      refine le_of_eq_of_le ?_ (hessNorm_sub_le' _ _ z)
      congr 1; funext i k z; ring
    refine (eLpNorm_mono_real ((hη j).smul hH) hpt).trans ((eLpNorm_add_le hp1).trans ?_)
    simp only [W, wNormH, locComm]
    gcongr ?_ + ?_
    · exact le_add_right (le_add_right le_add_self)
    · exact le_add_right le_add_self
  -- first derivatives
  have hC : ENNReal.ofReal (Real.sqrt lam) * eLpNorm (gradNorm ux) p μ ≤
      S ^ (1 / p.toReal) := by
    refine key _ (fun j => ENNReal.ofReal (Real.sqrt lam) *
      eLpNorm (fun z => η j z • gradNorm ux z) p μ) (hcov' hG _) fun j => ?_
    have hpt : ∀ z, ‖η j z • gradNorm ux z‖ ≤
        gradNorm (fun i z => ux i z * (η j z : ℂ) + u z * (ηx j i z : ℂ)) z +
        gradNorm (fun i z => u z * (ηx j i z : ℂ)) z := fun z => by
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (gradNorm_nonneg _ _),
        ← gradNorm_mul_real ux (η j) z]
      refine le_of_eq_of_le ?_ (gradNorm_sub_le' _ _ z)
      congr 1; funext i z; ring
    have h1 := (eLpNorm_mono_real (p := p) ((hη j).smul hG) hpt).trans (eLpNorm_add_le hp1)
    calc ENNReal.ofReal (Real.sqrt lam) * eLpNorm (fun z => η j z • gradNorm ux z) p μ
        ≤ ENNReal.ofReal (Real.sqrt lam) *
            eLpNorm (gradNorm fun i z => ux i z * (η j z : ℂ) + u z * (ηx j i z : ℂ)) p μ +
          ENNReal.ofReal (Real.sqrt lam) *
            eLpNorm (gradNorm fun i z => u z * (ηx j i z : ℂ)) p μ := by
          rw [← mul_add]; gcongr; exact h1
      _ ≤ W j := by
          simp only [W, wNormH, locComm]
          gcongr ?_ + ?_
          · exact le_add_right le_add_self
          · exact le_add_self
  -- zeroth order
  have hD : ENNReal.ofReal lam * eLpNorm u p μ ≤ S ^ (1 / p.toReal) := by
    refine key _ (fun j => ENNReal.ofReal lam * eLpNorm (fun z => η j z • u z) p μ)
      (hcov' hu _) fun j => ?_
    have e : (fun z => η j z • u z) = fun z => u z * (η j z : ℂ) := by
      funext z; simp only [Complex.real_smul]; ring
    rw [e]
    simp only [W, wNormH]
    exact le_add_right le_add_self
  have hsum : wNormH p Ω lam u ut ux uxx ≤ 4 * S ^ (1 / p.toReal) := by
    calc wNormH p Ω lam u ut ux uxx ≤ S ^ (1 / p.toReal) + S ^ (1 / p.toReal) +
          S ^ (1 / p.toReal) + S ^ (1 / p.toReal) := by
          unfold wNormH; gcongr
      _ = 4 * S ^ (1 / p.toReal) := by ring
  calc wNormH p Ω lam u ut ux uxx ^ p.toReal ≤ (4 * S ^ (1 / p.toReal)) ^ p.toReal :=
        ENNReal.rpow_le_rpow hsum hq.le
    _ = 4 ^ p.toReal * S := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne',
          ENNReal.rpow_one]

end ReactionDiffusionLib.ParabolicOblique.Assembly
end

/-!
## Summing localised estimates and absorbing

The global a-priori estimate is assembled from estimates for the localised pieces
`η_j u` in the `ℓ^p` sense. Abstractly, with `q ≥ 1` and a countable index set:
* localisation: `X^q ≤ C₀ Σ_j W_j^q` (`X` the global norm, `W_j` the norm of the `j`-th piece);
* piece estimates: `W_j ≤ N (F_j + δ Y_j + L_j)`;
* bounded overlap: `Σ_j F_j^q ≤ M F^q`, `Σ_j Y_j^q ≤ M X^q`, `Σ_j L_j^q ≤ M Lo^q`.
If `X < ∞` and `C₀ B N^q M δ^q ≤ 1/2` (`B = 2^{q−1} 2^{q−1}`), the `δ`-term is absorbed
(`rpow_le_of_sum_pieces`): `X^q ≤ 2 C₀ B N^q M (F^q + Lo^q)`, hence
`X ≤ (2 C₀ B N^q M)^{1/q} (F + Lo)` (`le_of_sum_pieces`). If moreover the lower-order quantity
is small compared with `X`, `Lo ≤ μ X` with `(2 C₀ B N^q M)^{1/q} μ ≤ 1/2` (in the application
`μ ≈ λ^{-1/2}`), it is absorbed as well (`le_of_sum_pieces_absorb`):
`X ≤ 2 (2 C₀ B N^q M)^{1/q} F`.

### References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
  §§8.3–8.5 (localisation, flattening, freezing and absorption; elliptic case).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Assembly

open scoped ENNReal NNReal

/-- `(a + b + c)^q ≤ 2^{q−1} 2^{q−1} (a^q + b^q + c^q)` for `q ≥ 1`. -/
theorem rpow_add3_le {q : ℝ} (hq : 1 ≤ q) (a b c : ℝ≥0∞) :
    (a + b + c) ^ q ≤ (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by
  have hk : (1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ (q - 1) := by
    simpa using ENNReal.rpow_le_rpow_of_exponent_le (x := 2) (by norm_num)
      (show (0 : ℝ) ≤ q - 1 by linarith)
  set k := (2 : ℝ≥0∞) ^ (q - 1)
  calc (a + b + c) ^ q ≤ k * ((a + b) ^ q + c ^ q) := ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
    _ ≤ k * (k * (a ^ q + b ^ q) + k * c ^ q) := by
        gcongr
        · exact ENNReal.rpow_add_le_mul_rpow_add_rpow _ _ hq
        · exact le_mul_of_one_le_left zero_le hk
    _ = k * k * (a ^ q + b ^ q + c ^ q) := by ring

/-- **Summing the pieces, `q`-th powers.** -/
theorem rpow_le_of_sum_pieces {ι : Type*} {q : ℝ} (hq : 1 ≤ q) {X F Lo C₀ N M δ : ℝ≥0∞}
    {W Fj Yj Lj : ι → ℝ≥0∞} (hX : X ≠ ∞) (hloc : X ^ q ≤ C₀ * ∑' j, W j ^ q)
    (hpiece : ∀ j, W j ≤ N * (Fj j + δ * Yj j + Lj j))
    (hF : ∑' j, Fj j ^ q ≤ M * F ^ q) (hY : ∑' j, Yj j ^ q ≤ M * X ^ q)
    (hL : ∑' j, Lj j ^ q ≤ M * Lo ^ q)
    (hsmall : C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M * δ ^ q ≤ 2⁻¹) :
    X ^ q ≤ 2 * (C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M *
      (F ^ q + Lo ^ q)) := by
  have hq0 : 0 ≤ q := zero_le_one.trans hq
  set B := (2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)
  have hW : ∀ j, W j ^ q ≤ N ^ q * B * (Fj j ^ q + δ ^ q * Yj j ^ q + Lj j ^ q) := fun j => by
    calc W j ^ q ≤ (N * (Fj j + δ * Yj j + Lj j)) ^ q := ENNReal.rpow_le_rpow (hpiece j) hq0
      _ = N ^ q * (Fj j + δ * Yj j + Lj j) ^ q := ENNReal.mul_rpow_of_nonneg _ _ hq0
      _ ≤ N ^ q * (B * (Fj j ^ q + (δ * Yj j) ^ q + Lj j ^ q)) := by
          gcongr; exact rpow_add3_le hq _ _ _
      _ = N ^ q * B * (Fj j ^ q + δ ^ q * Yj j ^ q + Lj j ^ q) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0]; ring
  have hsum : ∑' j, W j ^ q ≤ N ^ q * B * (M * F ^ q + δ ^ q * (M * X ^ q) + M * Lo ^ q) := by
    calc ∑' j, W j ^ q ≤ ∑' j, N ^ q * B * (Fj j ^ q + δ ^ q * Yj j ^ q + Lj j ^ q) :=
          tsum_le_tsum hW
      _ = N ^ q * B * (∑' j, Fj j ^ q + δ ^ q * ∑' j, Yj j ^ q + ∑' j, Lj j ^ q) := by
          rw [ENNReal.tsum_mul_left, tsum_add, tsum_add, ENNReal.tsum_mul_left]
      _ ≤ _ := by gcongr
  have hXq : X ^ q ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg hq0 hX
  have h : X ^ q ≤ C₀ * B * N ^ q * M * (F ^ q + Lo ^ q) + C₀ * B * N ^ q * M * δ ^ q * X ^ q :=
    by
    refine hloc.trans ((mul_le_mul_of_nonneg_left hsum zero_le).trans (le_of_eq ?_))
    ring
  exact absorb_le hXq hsmall h

/-- **Summing the pieces.** `X ≤ (2 C₀ B N^q M)^{1/q} (F + Lo)`. -/
theorem le_of_sum_pieces {ι : Type*} {q : ℝ} (hq : 1 ≤ q) {X F Lo C₀ N M δ : ℝ≥0∞}
    {W Fj Yj Lj : ι → ℝ≥0∞} (hX : X ≠ ∞) (hloc : X ^ q ≤ C₀ * ∑' j, W j ^ q)
    (hpiece : ∀ j, W j ≤ N * (Fj j + δ * Yj j + Lj j))
    (hF : ∑' j, Fj j ^ q ≤ M * F ^ q) (hY : ∑' j, Yj j ^ q ≤ M * X ^ q)
    (hL : ∑' j, Lj j ^ q ≤ M * Lo ^ q)
    (hsmall : C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M * δ ^ q ≤ 2⁻¹) :
    X ≤ (2 * (C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M)) ^ (1 / q) *
      (F + Lo) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have h := rpow_le_of_sum_pieces hq hX hloc hpiece hF hY hL hsmall
  set D := C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M
  have h1 : X = (X ^ q) ^ (1 / q) := by
    rw [← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one]
  have hFL : (F ^ q + Lo ^ q) ^ (1 / q) ≤ F + Lo := by
    refine (ENNReal.rpow_add_le_add_rpow _ _ (by positivity)
      (by rw [one_div]; exact inv_le_one_of_one_le₀ hq)).trans (le_of_eq ?_)
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.rpow_one]
  calc X = (X ^ q) ^ (1 / q) := h1
    _ ≤ (2 * (D * (F ^ q + Lo ^ q))) ^ (1 / q) := ENNReal.rpow_le_rpow h (by positivity)
    _ = (2 * D) ^ (1 / q) * (F ^ q + Lo ^ q) ^ (1 / q) := by
        rw [← mul_assoc, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    _ ≤ (2 * D) ^ (1 / q) * (F + Lo) := by gcongr

/-- **Summing the pieces and absorbing the lower-order part.** If moreover `Lo ≤ μ X` with
`(2 C₀ B N^q M)^{1/q} μ ≤ 1/2`, then `X ≤ 2 (2 C₀ B N^q M)^{1/q} F`. -/
theorem le_of_sum_pieces_absorb {ι : Type*} {q : ℝ} (hq : 1 ≤ q) {X F Lo C₀ N M δ μ : ℝ≥0∞}
    {W Fj Yj Lj : ι → ℝ≥0∞} (hX : X ≠ ∞) (hloc : X ^ q ≤ C₀ * ∑' j, W j ^ q)
    (hpiece : ∀ j, W j ≤ N * (Fj j + δ * Yj j + Lj j))
    (hF : ∑' j, Fj j ^ q ≤ M * F ^ q) (hY : ∑' j, Yj j ^ q ≤ M * X ^ q)
    (hL : ∑' j, Lj j ^ q ≤ M * Lo ^ q)
    (hsmall : C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M * δ ^ q ≤ 2⁻¹)
    (hLo : Lo ≤ μ * X)
    (hμ : (2 * (C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M)) ^ (1 / q) *
      μ ≤ 2⁻¹) :
    X ≤ 2 * ((2 * (C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M)) ^ (1 / q) *
      F) := by
  have h := le_of_sum_pieces hq hX hloc hpiece hF hY hL hsmall
  set E := (2 * (C₀ * ((2 : ℝ≥0∞) ^ (q - 1) * (2 : ℝ≥0∞) ^ (q - 1)) * N ^ q * M)) ^ (1 / q)
  refine absorb_le hX hμ (h.trans ?_)
  calc E * (F + Lo) ≤ E * (F + μ * X) := by gcongr
    _ = E * F + E * μ * X := by ring

end ReactionDiffusionLib.ParabolicOblique.Assembly
end
