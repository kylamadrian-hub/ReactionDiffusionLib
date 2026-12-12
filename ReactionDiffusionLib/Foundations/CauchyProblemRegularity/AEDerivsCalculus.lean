/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.CauchyProblemRegularity.WeakStrongSuperSubDefs
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Generic machinery for weak sub- and supersolutions (`HasAEDerivs`)

Calculus for functions with weak derivatives on the quadrant (`quadrant`, `HasAEDerivs`):
slices, absolute continuity and the fundamental theorem of calculus, products of powers and
exponentials, bounds on compact sets, and the assembly of `HasAEDerivs` from FTC identities.

## The quadrant
* `mem_quadrant`: `q ∈ quadrant t₀ ↔ t₀ < q.1 ∧ 0 < q.2` (`Iff.rfl`).
* `measurableSet_quadrant`: the quadrant is measurable.
* `quadrant_subset_pos`: `quadrant t₀ ⊆ Ioi 0 ×ˢ Ioi 0` for `t₀ ≥ 0`.
* `quadrant_subset_closed`: `quadrant t₀ ⊆ Ici t₀ ×ˢ Ici 0`.
* `ae_quadrant_of_forall`: a pointwise property on the quadrant holds a.e. on it.
* `aemeasurable_of_continuousOn_quadrant`: continuous on the quadrant ⇒ a.e.-measurable there.
* `uIcc_subset_Ioi_of_pos`: `uIcc a b ⊆ Ioi c` when `c < a`, `c < b`.

## Slices (avoid the slow higher-order unification of `ContinuousOn.comp`)
* `continuousOn_slice_t`: `ContinuousOn f S`, `(s, y) ∈ S` for `s ∈ I` ⇒
  `ContinuousOn (fun s => f (s, y)) I`.
* `continuousOn_slice_y`: same for `fun z => f (t, z)`.
  Tip: use them as `have := continuousOn_slice_t hf hI; exact this` when `f` is a big
  concrete function, since unifying with the expected type first can time out.

## Absolute continuity and the FTC on `[a, b]` (as `uIcc a b`)
* `ac_of_hasDerivAt_of_continuousOn`: derivative on `uIcc a b`, continuous there ⇒ AC.
* `ac_of_contDiffOn`: `ContDiffOn ℝ 1 f (uIcc a b)` ⇒ AC (often provable by `fun_prop`).
* `exists_lipschitzOnWith_of_hasDerivAt`: derivative on `Icc a b`, continuous there ⇒
  Lipschitz on `Icc a b`.
* `ftc_of_hasDerivAt_of_continuousOn`: same hypotheses ⇒ `IntervalIntegrable f'` and
  `f b − f a = ∫ f'` (classical FTC, packaged as a pair).
* `ac_ftc_of_ae`: AC with a.e. derivative `w` on `uIoc a b` ⇒ `IntervalIntegrable w` and
  `V b − V a = ∫ w`.
* `ftc_of_ac_ae`: same with the a.e. derivative on `uIcc a b`.
* `ac_of_eq_intervalIntegral`: `G x = G a + ∫_a^x G2` on `uIcc a b` ⇒ `G` is AC.
* `ae_hasDerivAt_of_eq_integral`: `G x = G a + ∫_a^x G2` on an open `S ⊇ uIcc a b` ⇒
  `HasDerivAt G (G2 x) x` for a.e. `x ∈ uIcc a b` (Lebesgue differentiation).
* `ac_exp_comp`: `f` AC ⇒ `exp ∘ f` AC.
* `ae_hasDerivAt_mul`: product rule for a.e. derivatives.

## Products, powers and exponentials (the shape `C F^p e^E` of typical barriers)
* `hasDerivAt_mul_rpow_mul_exp`: for `F x > 0`, the derivative of `C F^p e^E` at `x` is
  `C F(x)^p e^{E(x)} (p F'/F(x) + E')`.
* `continuousOn_mul_rpow_mul_exp`: `C F^p e^E` is continuous on `S` if `F`, `E` are
  continuous on `S` and `p > 0` (no sign condition on `F`).

## Bounds on compact sets
* `exists_abs_le_of_continuousOn`: continuous on `S ⊇ K`, `K` compact ⇒ `|f| ≤ M` on `K`.
* `abs_add_mul_le'`: `|a| ≤ M₁`, `|b| ≤ M₂`, `|d| ≤ L` ⇒ `|a + b d| ≤ M₁ + M₂ L`.
* `abs_mul_add_le'`: `|a| ≤ M₁`, `|f| ≤ M₂`, `|b| ≤ M₃` ⇒ `|a f + b| ≤ M₁ M₂ + M₃`.

## Building `HasAEDerivs`
* `hasAEDerivs_of_ftc`: assemble `HasAEDerivs` from the FTC pairs
  (integrability ∧ integral identity) in `t` and in `y`.

-/

public section

namespace ReactionDiffusionLib.Cauchy

open Set Filter Topology MeasureTheory Asymptotics ReactionDiffusionLib.Comparison

/-! ### The quadrant -/

theorem mem_quadrant {t₀ : ℝ} {q : ℝ × ℝ} : q ∈ quadrant t₀ ↔ t₀ < q.1 ∧ 0 < q.2 := Iff.rfl

theorem measurableSet_quadrant (t₀ : ℝ) : MeasurableSet (quadrant t₀) :=
  measurableSet_Ioi.prod measurableSet_Ioi

theorem quadrant_subset_pos {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    quadrant t₀ ⊆ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ) := fun _q hq =>
  ⟨mem_Ioi.2 (ht₀.trans_lt (mem_quadrant.1 hq).1), (mem_quadrant.1 hq).2⟩

theorem quadrant_subset_closed (t₀ : ℝ) : quadrant t₀ ⊆ Ici t₀ ×ˢ Ici (0 : ℝ) := fun _q hq =>
  ⟨mem_Ici.2 (mem_quadrant.1 hq).1.le, mem_Ici.2 (mem_quadrant.1 hq).2.le⟩

theorem ae_quadrant_of_forall {P : ℝ × ℝ → Prop} {t₀ : ℝ}
    (h : ∀ t y, t₀ < t → 0 < y → P (t, y)) :
    ∀ᵐ q ∂(volume.restrict (quadrant t₀)), P q :=
  ae_restrict_of_forall_mem (measurableSet_quadrant t₀) fun q hq =>
    h q.1 q.2 (mem_quadrant.1 hq).1 (mem_quadrant.1 hq).2

theorem aemeasurable_of_continuousOn_quadrant {f : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hf : ContinuousOn f (quadrant t₀)) : AEMeasurable f (volume.restrict (quadrant t₀)) :=
  hf.aemeasurable (measurableSet_quadrant t₀)

theorem uIcc_subset_Ioi_of_pos {a b c : ℝ} (ha : c < a) (hb : c < b) :
    uIcc a b ⊆ Ioi c := fun _ hx => mem_Ioi.2 (lt_of_lt_of_le (lt_min ha hb) hx.1)

/-! ### Slices -/

theorem continuousOn_slice_t {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {I : Set ℝ} {y : ℝ}
    (hf : ContinuousOn f S) (hI : ∀ s ∈ I, ((s, y) : ℝ × ℝ) ∈ S) :
    ContinuousOn (fun s => f (s, y)) I :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn hI

theorem continuousOn_slice_y {f : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {I : Set ℝ} {t : ℝ}
    (hf : ContinuousOn f S) (hI : ∀ z ∈ I, ((t, z) : ℝ × ℝ) ∈ S) :
    ContinuousOn (fun z => f (t, z)) I :=
  hf.comp (continuous_const.prodMk continuous_id).continuousOn hI

/-! ### Absolute continuity and the FTC -/

/-- A function with a derivative on `uIcc a b` that is continuous there is absolutely
continuous on `uIcc a b`. -/
theorem ac_of_hasDerivAt_of_continuousOn {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc
  refine LipschitzOnWith.absolutelyContinuousOnInterval (K := C.toNNReal) ?_
  refine (convex_uIcc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) fun x hx => ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC x hx).trans (Real.le_coe_toNNReal C)

/-- A function with a derivative on `Icc a b` that is continuous there is Lipschitz on
`Icc a b`. -/
theorem exists_lipschitzOnWith_of_hasDerivAt {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (Icc a b)) :
    ∃ L : NNReal, LipschitzOnWith L f (Icc a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨C.toNNReal, (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt) fun x hx => ?_⟩
  rw [← NNReal.coe_le_coe, coe_nnNorm]
  exact (hC x hx).trans (Real.le_coe_toNNReal C)

/-- A `C¹` function on `uIcc a b` is absolutely continuous there. -/
theorem ac_of_contDiffOn {f : ℝ → ℝ} {a b : ℝ} (hf : ContDiffOn ℝ 1 f (uIcc a b)) :
    AbsolutelyContinuousOnInterval f a b := by
  obtain ⟨K, hK⟩ := hf.exists_lipschitzOnWith one_ne_zero (convex_uIcc a b) isCompact_uIcc
  exact hK.absolutelyContinuousOnInterval

/-- Classical FTC, packaged as in the fields of `HasAEDerivs`. -/
theorem ftc_of_hasDerivAt_of_continuousOn {f f' : ℝ → ℝ} {a b : ℝ}
    (hd : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x) (hc : ContinuousOn f' (uIcc a b)) :
    IntervalIntegrable f' volume a b ∧ f b - f a = ∫ x in a..b, f' x := by
  have hint := hc.intervalIntegrable (μ := volume)
  exact ⟨hint, (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint).symm⟩

/-- FTC for an absolutely continuous function with an a.e. derivative `w` on `uIoc a b`. -/
theorem ac_ftc_of_ae {V w : ℝ → ℝ} {a b : ℝ} (hV : AbsolutelyContinuousOnInterval V a b)
    (hw : ∀ᵐ x, x ∈ uIoc a b → HasDerivAt V (w x) x) :
    IntervalIntegrable w volume a b ∧ V b - V a = ∫ x in a..b, w x := by
  have hae : ∀ᵐ x, x ∈ uIoc a b → deriv V x = w x := by
    filter_upwards [hw] with x hx hxI
    exact (hx hxI).deriv
  have hae' : (fun x => deriv V x) =ᵐ[volume.restrict (uIoc a b)] w :=
    (ae_restrict_iff' measurableSet_uIoc).2 hae
  refine ⟨hV.intervalIntegrable_deriv.congr_ae hae', ?_⟩
  rw [← hV.integral_deriv_eq_sub]
  exact intervalIntegral.integral_congr_ae hae

/-- FTC for an absolutely continuous function with an a.e. derivative on `uIcc a b`. -/
theorem ftc_of_ac_ae {f f' : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b)
    (hae : ∀ᵐ x, x ∈ uIcc a b → HasDerivAt f (f' x) x) :
    IntervalIntegrable f' volume a b ∧ f b - f a = ∫ x in a..b, f' x :=
  ac_ftc_of_ae hf (by filter_upwards [hae] with x hx hxI using hx (uIoc_subset_uIcc hxI))

/-- A function given by an integral is absolutely continuous. -/
theorem ac_of_eq_intervalIntegral {G G2 : ℝ → ℝ} {a b : ℝ}
    (hint : IntervalIntegrable G2 volume a b)
    (heq : ∀ x ∈ uIcc a b, G x = G a + ∫ z in a..x, G2 z) :
    AbsolutelyContinuousOnInterval G a b := by
  have h := hint.absolutelyContinuousOnInterval_intervalIntegral (c := a) left_mem_uIcc
  have hc := ((LipschitzWith.const (G a)).lipschitzOnWith
    (s := uIcc a b)).absolutelyContinuousOnInterval
  exact (hc.fun_add h).congr fun x hx => (heq x hx).symm

/-- Lebesgue differentiation for a function given by an integral on an open set. -/
theorem ae_hasDerivAt_of_eq_integral {G G2 : ℝ → ℝ} {a b : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hab : uIcc a b ⊆ S) (hint : IntervalIntegrable G2 volume a b)
    (heq : ∀ x ∈ S, G x = G a + ∫ z in a..x, G2 z) :
    ∀ᵐ x, x ∈ uIcc a b → HasDerivAt G (G2 x) x := by
  filter_upwards [hint.ae_hasDerivAt_integral] with x hx hxI
  have h := (hx hxI a left_mem_uIcc).const_add (G a)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hS.mem_nhds (hab hxI)] with z hz using heq z hz

/-- `exp ∘ f` is absolutely continuous if `f` is. -/
theorem ac_exp_comp {f : ℝ → ℝ} {a b : ℝ} (hf : AbsolutelyContinuousOnInterval f a b) :
    AbsolutelyContinuousOnInterval (fun x => Real.exp (f x)) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  have hL : LipschitzOnWith (Real.exp C).toNNReal Real.exp (Icc (-C) C) := by
    refine (convex_Icc (-C) C).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt) fun x hx => ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x),
      Real.coe_toNNReal _ (Real.exp_pos C).le]
    exact Real.exp_le_exp.2 hx.2
  exact hL.comp_absolutelyContinuousOnInterval (fun x hx => by
    have := hC x hx
    rw [Real.norm_eq_abs] at this
    exact abs_le.1 this) hf

/-- Product rule for a.e. derivatives. -/
theorem ae_hasDerivAt_mul {f g f' g' : ℝ → ℝ} {I : Set ℝ}
    (hf : ∀ᵐ x, x ∈ I → HasDerivAt f (f' x) x) (hg : ∀ᵐ x, x ∈ I → HasDerivAt g (g' x) x) :
    ∀ᵐ x, x ∈ I → HasDerivAt (fun x => f x * g x) (f' x * g x + f x * g' x) x := by
  filter_upwards [hf, hg] with x h1 h2 hx using (h1 hx).mul (h2 hx)

/-! ### Products, powers and exponentials -/

/-- Derivative of `C F^p e^E` at a point where `F > 0`. -/
theorem hasDerivAt_mul_rpow_mul_exp {F E : ℝ → ℝ} {F' E' C p x : ℝ} (hF : 0 < F x)
    (hFd : HasDerivAt F F' x) (hEd : HasDerivAt E E' x) :
    HasDerivAt (fun s => C * F s ^ p * Real.exp (E s))
      (C * F x ^ p * Real.exp (E x) * (p * (F' / F x) + E')) x := by
  have hd := ((hFd.rpow_const (p := p) (Or.inl hF.ne')).const_mul C).mul hEd.exp
  refine hd.congr_deriv ?_
  rw [Real.rpow_sub_one hF.ne']
  field_simp

/-- Continuity of `C F^p e^E` for `p > 0` (no positivity of `F` needed beyond `rpow`'s
convention: `x ↦ x^p` is continuous on `ℝ` for `p > 0`). -/
theorem continuousOn_mul_rpow_mul_exp {X : Type*} [TopologicalSpace X] {F E : X → ℝ}
    {S : Set X} {C p : ℝ} (hp : 0 < p) (hF : ContinuousOn F S) (hE : ContinuousOn E S) :
    ContinuousOn (fun q => C * F q ^ p * Real.exp (E q)) S :=
  (continuousOn_const.mul (hF.rpow_const fun _ _ => Or.inr hp.le)).mul hE.rexp

/-! ### Bounds on compact sets -/

theorem exists_abs_le_of_continuousOn {f : ℝ × ℝ → ℝ} {S K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKS : K ⊆ S) (hf : ContinuousOn f S) : ∃ M, ∀ q ∈ K, |f q| ≤ M := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hf.mono hKS)
  exact ⟨M, fun q hq => by simpa [Real.norm_eq_abs] using hM q hq⟩

theorem abs_add_mul_le' {a b d M₁ M₂ L : ℝ} (h1 : |a| ≤ M₁) (h2 : |b| ≤ M₂) (h3 : |d| ≤ L) :
    |a + b * d| ≤ M₁ + M₂ * L := by
  calc |a + b * d| ≤ |a| + |b| * |d| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ M₁ + M₂ * L :=
      add_le_add h1 (mul_le_mul h2 h3 (abs_nonneg _) ((abs_nonneg _).trans h2))

theorem abs_mul_add_le' {a f b M₁ M₂ M₃ : ℝ} (h1 : |a| ≤ M₁) (h2 : |f| ≤ M₂) (h3 : |b| ≤ M₃) :
    |a * f + b| ≤ M₁ * M₂ + M₃ := by
  calc |a * f + b| ≤ |a| * |f| + |b| := by rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ M₁ * M₂ + M₃ :=
      add_le_add (mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)) h3

/-! ### Building `HasAEDerivs` -/

theorem hasAEDerivs_of_ftc {v vt vy vyy : ℝ × ℝ → ℝ} {t₀ : ℝ}
    (hc : ContinuousOn v (Ici t₀ ×ˢ Ici 0))
    (hy : ∀ t y, t₀ < t → 0 < y → HasDerivAt (fun z => v (t, z)) (vy (t, y)) y)
    (ht : ∀ y t₁ t₂, 0 < y → t₀ < t₁ → t₀ < t₂ →
      IntervalIntegrable (fun s => vt (s, y)) volume t₁ t₂ ∧
      v (t₂, y) - v (t₁, y) = ∫ s in t₁..t₂, vt (s, y))
    (hyy : ∀ t y₁ y₂, t₀ < t → 0 < y₁ → 0 < y₂ →
      IntervalIntegrable (fun z => vyy (t, z)) volume y₁ y₂ ∧
      vy (t, y₂) - vy (t, y₁) = ∫ z in y₁..y₂, vyy (t, z))
    (hmt : AEMeasurable vt (volume.restrict (quadrant t₀)))
    (hmyy : AEMeasurable vyy (volume.restrict (quadrant t₀)))
    (hb : ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ quadrant t₀ →
      ∃ M : ℝ, ∀ q ∈ K, |vt q| ≤ M ∧ |vyy q| ≤ M) :
    HasAEDerivs v vt vy vyy t₀ where
  continuousOn := hc
  hasDerivAt_y := hy
  intervalIntegrable_t y t₁ t₂ h0 h1 h2 := (ht y t₁ t₂ h0 h1 h2).1
  eq_integral_t y t₁ t₂ h0 h1 h2 := (ht y t₁ t₂ h0 h1 h2).2
  intervalIntegrable_yy t y₁ y₂ h0 h1 h2 := (hyy t y₁ y₂ h0 h1 h2).1
  eq_integral_yy t y₁ y₂ h0 h1 h2 := (hyy t y₁ y₂ h0 h1 h2).2
  aemeasurable_t := hmt
  aemeasurable_yy := hmyy
  bddOnCompact := hb

end ReactionDiffusionLib.Cauchy
