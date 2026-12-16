/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicEmbedding.Defs.IsW21pSobolev
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.HyperplaneReflection
public import ReactionDiffusionLib.ParabolicEmbedding.Internal.Bounded.WeakToStrong
import TauCeti.Analysis.Sobolev.WeakDeriv.Translation

/-!
# Even reflection in time of `W^{2,1}_p` functions (internal)

On `ℝⁿ × ℝ` (`EuclideanSpace ℝ (Fin n) × ℝ`) with the time coordinate `t`, this file transports
Chen's weak class `IsW21pSobolev` (Definition 1.1) along the elementary operations used to extend a
function on `Ω × (0, T)` in time:

* `IsW21pSobolev.of_subset`: restriction to a subset with the same interior;
* `IsW21pSobolev.translate`: time translation `Ω × (a, b) → Ω × (a - c, b - c)`;
* `IsW21pSobolev.reflectTime`: even reflection across `{t = 0}` from the half
  `Ω × ((-L, L) ∩ {σ t > 0})` (`tHalf`, `σ = ±1`) to `Ω × (-L, L)`, through the weighted reflection
  of `HyperplaneReflection.lean` with the single node `-1`; the time derivative is reflected oddly.
  Each `L^p` norm at most doubles (`eLpNorm_reflT_le`).

## References

* Y.-Z. Chen (陈亚浙), 二阶抛物型偏微分方程 [Second Order Parabolic Partial Differential Equations] (in Chinese),
  Peking University Press, 2003, Ch. 2, Definition 1.1 and Theorem 1.1.
* See also L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010.
-/

@[expose] public section
noncomputable section

namespace ReactionDiffusionLib.ParabolicEmbedding.Bounded

open MeasureTheory Set Filter TopologicalSpace TauCeti
open scoped ENNReal NNReal Topology

variable {n : ℕ}

local notation "𝕏" => EuclideanSpace ℝ (Fin n) × ℝ

/-! ### Restriction and translation -/

theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.of_subset
    {p : ℝ} {Q Q' : Set 𝕏} {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21pSobolev p Q u ut ux uxx) (hsub : Q' ⊆ Q)
    (hint : interior Q' = interior Q) : IsW21pSobolev p Q' u ut ux uxx := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  have hm := Measure.restrict_mono (μ := (volume : Measure 𝕏)) hsub le_rfl
  have hO : (⟨interior Q', isOpen_interior⟩ : Opens 𝕏) = ⟨interior Q, isOpen_interior⟩ := by
    simp only [hint]
  refine ⟨hu.mono_measure hm, fun i => (hux i).mono_measure hm,
    fun i j => (huxx i j).mono_measure hm, hut.mono_measure hm, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [hO]; exact hdu i
  · rw [hO]; exact hdux i j
  · rw [hO]; exact hdt

/-- The time translation `y ↦ y + (0, c)`. -/
def tShift (c : ℝ) (y : 𝕏) : 𝕏 := y + ((0 : EuclideanSpace ℝ (Fin n)), c)

theorem measurePreserving_tShift (c : ℝ) :
    MeasurePreserving (tShift (n := n) c) volume volume :=
  measurePreserving_add_right volume _

theorem preimage_tShift_prod (Ω : Set (EuclideanSpace ℝ (Fin n))) (a b c : ℝ) :
    tShift (n := n) c ⁻¹' (Ω ×ˢ Ioo a b) = Ω ×ˢ Ioo (a - c) (b - c) := by
  ext ⟨x, t⟩
  simp only [tShift, mem_preimage, Prod.mk_add_mk, add_zero, mem_prod, mem_Ioo]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩

theorem memLp_comp_tShift {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) {a b c : ℝ} {f : 𝕏 → ℂ}
    (hf : MemLp f p (volume.restrict (Ω ×ˢ Ioo a b))) :
    MemLp (fun y => f (tShift c y)) p (volume.restrict (Ω ×ˢ Ioo (a - c) (b - c))) := by
  have hm := (measurePreserving_tShift (n := n) c).restrict_preimage
    (hΩ.prod measurableSet_Ioo (s := Ω) (t := Ioo a b))
  rw [preimage_tShift_prod] at hm
  exact hf.comp_measurePreserving hm

theorem eLpNorm_comp_tShift {p : ℝ≥0∞} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasurableSet Ω) {a b c : ℝ} {f : 𝕏 → ℂ}
    (hf : AEStronglyMeasurable f (volume.restrict (Ω ×ˢ Ioo a b))) :
    eLpNorm (fun y => f (tShift c y)) p (volume.restrict (Ω ×ˢ Ioo (a - c) (b - c))) =
      eLpNorm f p (volume.restrict (Ω ×ˢ Ioo a b)) := by
  have hm := (measurePreserving_tShift (n := n) c).restrict_preimage
    (hΩ.prod measurableSet_Ioo (s := Ω) (t := Ioo a b))
  rw [preimage_tShift_prod] at hm
  exact eLpNorm_comp_measurePreserving hf hm

theorem isOpen_prod_Ioo {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (a b : ℝ) :
    IsOpen (Ω ×ˢ Ioo a b) :=
  hΩ.prod isOpen_Ioo

/-- **Time translation.** -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.translate
    {p : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    {a b : ℝ} {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ} {uxx : Fin n → Fin n → 𝕏 → ℂ}
    (h : IsW21pSobolev p (Ω ×ˢ Ioo a b) u ut ux uxx) (c : ℝ) :
    IsW21pSobolev p (Ω ×ˢ Ioo (a - c) (b - c)) (fun y => u (tShift c y))
      (fun y => ut (tShift c y)) (fun i y => ux i (tShift c y))
      (fun i j y => uxx i j (tShift c y)) := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  have hm := hΩ.measurableSet
  have hmaps : MapsTo (· + ((0 : EuclideanSpace ℝ (Fin n)), c))
      ((⟨interior (Ω ×ˢ Ioo (a - c) (b - c)), isOpen_interior⟩ : Opens 𝕏) : Set 𝕏)
      ((⟨interior (Ω ×ˢ Ioo a b), isOpen_interior⟩ : Opens 𝕏) : Set 𝕏) := by
    intro y hy
    simp only [Opens.coe_mk, (isOpen_prod_Ioo hΩ _ _).interior_eq] at hy ⊢
    have := (preimage_tShift_prod (n := n) Ω a b c).symm ▸ hy
    exact this
  exact ⟨memLp_comp_tShift hm hu, fun i => memLp_comp_tShift hm (hux i),
    fun i j => memLp_comp_tShift hm (huxx i j), memLp_comp_tShift hm hut,
    fun i => (hdu i).comp_add_right hmaps, fun i j => (hdux i j).comp_add_right hmaps,
    hdt.comp_add_right hmaps⟩

/-! ### Reflection across `{t = 0}` -/

/-- `σ` times the time coordinate. -/
def tL (σ : ℝ) : 𝕏 →L[ℝ] ℝ := σ • ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin n)) ℝ

/-- The normal vector `(0, σ)`. -/
def tN (σ : ℝ) : 𝕏 := (0, σ)

theorem tL_apply (σ : ℝ) (y : 𝕏) : tL σ y = σ * y.2 := by simp [tL]

theorem tL_tN {σ : ℝ} (hσ : σ * σ = 1) : tL (n := n) σ (tN σ) = 1 := by
  simp [tL, tN, hσ]

theorem tL_space (σ : ℝ) (i : Fin n) :
    tL σ ((EuclideanSpace.single i (1 : ℝ), (0 : ℝ)) : 𝕏) = 0 := by
  simp [tL]

theorem hdil_tL {σ : ℝ} (hσ : σ * σ = 1) (c : ℝ) (y : 𝕏) :
    hdil (tL σ) (tN σ) c y = (y.1, c * y.2) := by
  rw [hdil_apply, tL_apply]
  ext
  · simp [tN]
  · simp only [tN, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    linear_combination (c - 1) * y.2 * hσ

/-- The half `Ω × ((-L, L) ∩ {σ t > 0})` of the cylinder `Ω × (-L, L)`. -/
def tHalf (Ω : Set (EuclideanSpace ℝ (Fin n))) (L σ : ℝ) : Set 𝕏 :=
  Ω ×ˢ (Ioo (-L) L ∩ {t | 0 < σ * t})

theorem isOpen_tHalf {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (L σ : ℝ) :
    IsOpen (tHalf Ω L σ) :=
  hΩ.prod (isOpen_Ioo.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id)))

theorem tHalf_subset (Ω : Set (EuclideanSpace ℝ (Fin n))) (L σ : ℝ) :
    tHalf Ω L σ ⊆ Ω ×ˢ Ioo (-L) L :=
  prod_mono le_rfl inter_subset_left

theorem tHalf_subset_pos (Ω : Set (EuclideanSpace ℝ (Fin n))) (L σ : ℝ) :
    tHalf Ω L σ ⊆ {y : 𝕏 | 0 < tL σ y} := by
  rintro y ⟨-, -, hy⟩
  simpa [tL_apply] using hy

theorem coe_upperOpens_tL {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (L σ : ℝ) :
    ((upperOpens (tL σ) ⟨Ω ×ˢ Ioo (-L) L, isOpen_prod_Ioo hΩ _ _⟩ : Opens 𝕏) : Set 𝕏) =
      tHalf Ω L σ := by
  ext y
  simp only [coe_upperOpens, Opens.coe_mk, tHalf, tL_apply, mem_inter_iff, mem_prod,
    mem_ofPred_eq]
  tauto

/-- The weak-derivative domain of `IsW21pSobolev` on `tHalf` is the upper part of the
cylinder. -/
theorem opens_interior_tHalf {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (L σ : ℝ) :
    (⟨interior (tHalf Ω L σ), isOpen_interior⟩ : Opens 𝕏) =
      upperOpens (tL σ) ⟨Ω ×ˢ Ioo (-L) L, isOpen_prod_Ioo hΩ _ _⟩ := by
  ext y
  rw [coe_upperOpens_tL hΩ, Opens.coe_mk, (isOpen_tHalf hΩ L σ).interior_eq]

theorem opens_interior_prod_Ioo {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) (a b : ℝ) :
    (⟨interior (Ω ×ˢ Ioo a b), isOpen_interior⟩ : Opens 𝕏) =
      ⟨Ω ×ˢ Ioo a b, isOpen_prod_Ioo hΩ _ _⟩ := by
  ext y
  rw [Opens.coe_mk, Opens.coe_mk, (isOpen_prod_Ioo hΩ a b).interior_eq]

/-- The time reflection with weights `w` at the node `-1`. -/
def reflT (σ : ℝ) (w : Fin 1 → ℝ) (g : 𝕏 → ℂ) : 𝕏 → ℂ :=
  hrefl (tL σ) (tN σ) w ![-1] g

theorem reflT_of_mem {σ : ℝ} (w : Fin 1 → ℝ) {Ω : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {g : 𝕏 → ℂ} {y : 𝕏} (hy : y ∈ tHalf Ω L σ) :
    reflT σ w ((tHalf Ω L σ).indicator g) y = g y := by
  have h := tHalf_subset_pos Ω L σ hy
  rw [reflT, hrefl_of_nonneg _ _ _ (le_of_lt h), indicator_of_mem hy]

theorem reflT_smul (σ : ℝ) (w : Fin 1 → ℝ) (c : ℝ) (g : 𝕏 → ℂ) :
    reflT σ w (fun y => c • g y) = fun y => c • reflT σ w g y := by
  funext y
  by_cases hy : 0 ≤ tL σ y
  · simp [reflT, hrefl_of_nonneg _ _ _ hy]
  · simp [reflT, hrefl_of_neg _ _ _ (not_le.1 hy), mul_left_comm]

theorem hO_reflT {σ : ℝ} (hσ : σ * σ = 1) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω)
    (L : ℝ) :
    ∀ y ∈ (⟨Ω ×ˢ Ioo (-L) L, isOpen_prod_Ioo hΩ _ _⟩ : Opens 𝕏), tL σ y < 0 →
      ∀ j, hdil (tL σ) (tN σ) (![-1] j) y ∈
        (⟨Ω ×ˢ Ioo (-L) L, isOpen_prod_Ioo hΩ _ _⟩ : Opens 𝕏) := by
  intro y hy _ j
  have hj : (![(-1 : ℝ)] j) = -1 := by simp
  rw [hj, hdil_tL hσ]
  obtain ⟨h1, h2, h3⟩ := hy
  exact ⟨h1, by linarith, by linarith⟩

theorem node_neg : ∀ j : Fin 1, (![(-1 : ℝ)] j) < 0 := by
  intro j; simp

variable {p : ℝ}

theorem integrableOn_indicator_tHalf (hp : 1 ≤ p) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) {L σ : ℝ} (hfin : volume (Ω ×ˢ Ioo (-L) L) < ⊤) {f : 𝕏 → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (tHalf Ω L σ))) (H : Set 𝕏) :
    IntegrableOn ((tHalf Ω L σ).indicator f) H volume := by
  have : IsFiniteMeasure (volume.restrict (tHalf Ω L σ)) :=
    ⟨by rw [Measure.restrict_apply_univ]
        exact lt_of_le_of_lt (measure_mono (tHalf_subset Ω L σ)) hfin⟩
  have hi := hf.integrable (ENNReal.one_le_ofReal.2 hp)
  exact ((integrable_indicator_iff (isOpen_tHalf hΩ L σ).measurableSet).2 hi).integrableOn

theorem eLpNorm_indicator_restrict_le {μ : Measure 𝕏} {q : ℝ≥0∞} {Q H : Set 𝕏}
    (hQ : MeasurableSet Q) (f : 𝕏 → ℂ) :
    eLpNorm (Q.indicator f) q (μ.restrict H) ≤ eLpNorm f q (μ.restrict Q) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hQ.nullMeasurableSet, Measure.restrict_restrict hQ]
  exact eLpNorm_mono_measure _ (Measure.restrict_mono inter_subset_left le_rfl)

/-- **`L^p` bound for the time reflection:** the norm at most doubles. -/
theorem eLpNorm_reflT_le {σ : ℝ} (hσ : σ * σ = 1) (hp : 1 ≤ p) {w : Fin 1 → ℝ}
    (hw : ‖w 0‖ₑ = 1) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {L : ℝ}
    (hfin : volume (Ω ×ˢ Ioo (-L) L) < ⊤) {f : 𝕏 → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (tHalf Ω L σ))) :
    eLpNorm (reflT σ w ((tHalf Ω L σ).indicator f)) (ENNReal.ofReal p) volume ≤
      2 * eLpNorm f (ENNReal.ofReal p) (volume.restrict (tHalf Ω L σ)) := by
  have hi := integrableOn_indicator_tHalf hp hΩ hfin hf {y : 𝕏 | 0 < tL σ y}
  refine (eLpNorm_hrefl_le volume (tL_tN hσ) node_neg (d := w) (ENNReal.one_le_ofReal.2 hp)
    ENNReal.ofReal_ne_top hi.aestronglyMeasurable).trans ?_
  have h2 : (1 + ∑ j : Fin 1, ‖w j‖ₑ * ENNReal.ofReal |(![(-1 : ℝ)] j)⁻¹| ^
      (1 / ENNReal.ofReal p).toReal) = 2 := by
    simp [hw, one_add_one_eq_two]
  rw [h2]
  gcongr
  exact eLpNorm_indicator_restrict_le (isOpen_tHalf hΩ L σ).measurableSet f

theorem memLp_reflT {σ : ℝ} (hσ : σ * σ = 1) (hp : 1 ≤ p) {w : Fin 1 → ℝ}
    (hw : ‖w 0‖ₑ = 1) {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {L : ℝ}
    (hfin : volume (Ω ×ˢ Ioo (-L) L) < ⊤) {f : 𝕏 → ℂ}
    (hf : MemLp f (ENNReal.ofReal p) (volume.restrict (tHalf Ω L σ))) (S : Set 𝕏) :
    MemLp (reflT σ w ((tHalf Ω L σ).indicator f)) (ENNReal.ofReal p) (volume.restrict S) := by
  have hi := integrableOn_indicator_tHalf hp hΩ hfin hf {y : 𝕏 | 0 < tL σ y}
  have hm : MemLp (reflT σ w ((tHalf Ω L σ).indicator f)) (ENNReal.ofReal p) volume := by
    exact lt_of_le_of_lt (eLpNorm_reflT_le hσ hp hw hΩ hfin hf)
      (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hf.eLpNorm_lt_top)
  exact hm.restrict S

/-- **Even reflection in time.** A function in `W^{2,1}_p` of the half
`Ω × ((-L, L) ∩ {σ t > 0})` (`σ = ±1`), on a cylinder of finite measure, reflects evenly across
`{t = 0}` to a function in `W^{2,1}_p(Ω × (-L, L))`; the time derivative reflects oddly. -/
theorem _root_.ReactionDiffusionLib.ParabolicEmbedding.IsW21pSobolev.reflectTime
    {σ : ℝ} (hσ : σ * σ = 1) (hp : 1 ≤ p)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsOpen Ω) {L : ℝ}
    (hfin : volume (Ω ×ˢ Ioo (-L) L) < ⊤) {u ut : 𝕏 → ℂ} {ux : Fin n → 𝕏 → ℂ}
    {uxx : Fin n → Fin n → 𝕏 → ℂ} (h : IsW21pSobolev p (tHalf Ω L σ) u ut ux uxx) :
    IsW21pSobolev p (Ω ×ˢ Ioo (-L) L)
      (reflT σ ![1] ((tHalf Ω L σ).indicator u))
      (reflT σ (fun j => ![(1 : ℝ)] j * ![(-1 : ℝ)] j) ((tHalf Ω L σ).indicator ut))
      (fun i => reflT σ ![1] ((tHalf Ω L σ).indicator (ux i)))
      (fun i j => reflT σ ![1] ((tHalf Ω L σ).indicator (uxx i j))) := by
  obtain ⟨hu, hux, huxx, hut, hdu, hdux, hdt⟩ := h
  set Q := tHalf Ω L σ with hQ
  have hℓν := tL_tN (n := n) hσ
  have hO := hO_reflT (n := n) hσ hΩ L
  have hw1 : ‖(![(1 : ℝ)] 0)‖ₑ = 1 := by simp
  have hw2 : ‖((fun j => ![(1 : ℝ)] j * ![(-1 : ℝ)] j) 0)‖ₑ = 1 := by simp
  have hI := fun {f : 𝕏 → ℂ} (hf : MemLp f (ENNReal.ofReal p) (volume.restrict Q)) =>
    integrableOn_indicator_tHalf hp hΩ hfin hf {y : 𝕏 | 0 < tL σ y}
  have hUO := opens_interior_tHalf (n := n) hΩ L σ
  have hint := opens_interior_prod_Ioo (n := n) hΩ (-L) L
  have hcoe := coe_upperOpens_tL (n := n) hΩ L σ
  rw [hUO] at hdu hdux hdt
  -- the weak derivatives of the indicators on the upper part
  have hind {f f' : 𝕏 → ℂ} {v : 𝕏}
      (hf : HasWeakLineDerivOn volume
        (upperOpens (tL σ) ⟨Ω ×ˢ Ioo (-L) L, isOpen_prod_Ioo hΩ _ _⟩) f f' v) :
      HasWeakLineDerivOn volume
        (upperOpens (tL σ) ⟨Ω ×ˢ Ioo (-L) L, isOpen_prod_Ioo hΩ _ _⟩) (Q.indicator f)
        (Q.indicator f') v := by
    have h := hf.indicator
    rwa [hcoe] at h
  refine ⟨memLp_reflT hσ hp hw1 hΩ hfin hu _, fun i => memLp_reflT hσ hp hw1 hΩ hfin (hux i) _,
    fun i j => memLp_reflT hσ hp hw1 hΩ hfin (huxx i j) _,
    memLp_reflT hσ hp hw2 hΩ hfin hut _, fun i => ?_, fun i j => ?_, ?_⟩
  · rw [hint]
    exact hasWeakLineDerivOn_hrefl_tangent volume hℓν node_neg hO (tL_space σ i)
      (hind (hdu i)) (hI hu) (hI (hux i)) _
  · rw [hint]
    exact hasWeakLineDerivOn_hrefl_tangent volume hℓν node_neg hO (tL_space σ j)
      (hind (hdux i j)) (hI (hux i)) (hI (huxx i j)) _
  · rw [hint]
    -- the time direction `(0, 1) = σ • (0, σ)`
    have e1 : σ • ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) = tN σ := by simp [tN]
    have e2 : σ • (tN σ : 𝕏) = ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
      simp [tN, hσ]
    have hdt' := hind (e1 ▸ hdt.smul_direction σ)
    have hut' : MemLp (σ • ut) (ENNReal.ofReal p) (volume.restrict Q) := hut.const_smul σ
    have hN := hasWeakLineDerivOn_hrefl_normal volume hℓν node_neg hO hdt' (hI hu) (hI hut')
      (d := ![(1 : ℝ)]) (by simp)
    have hN' := hN.smul_direction σ
    rw [e2] at hN'
    refine hN'.congr_ae_deriv (Eventually.of_forall fun y => ?_)
    have hsm : Q.indicator (σ • ut) = fun y => σ • Q.indicator ut y := by
      funext y; by_cases hy : y ∈ Q <;> simp [hy, Complex.real_smul]
    change σ • reflT σ _ (Q.indicator (σ • ut)) y = reflT σ _ (Q.indicator ut) y
    rw [hsm, reflT_smul, smul_smul, hσ, one_smul]

end ReactionDiffusionLib.ParabolicEmbedding.Bounded

end
