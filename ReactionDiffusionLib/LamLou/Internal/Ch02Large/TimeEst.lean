/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.Energy
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeReg
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeWeight
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Est

/-!
# The time estimate `‖u_t − a'‖` for large diffusion (internal)

Lam–Lou, Remark 2.2.12 (p. 45). Let `u > 0` with
`PerData` solve `u_t − d Δu − c u = ℓ u`, `d > 0`, `c` continuous, `|c|, |ℓ| ≤ M`; let
`a(t) = ⨍_Ω u(·, t)` (`savg`), `a'(t) = ⨍_Ω (c + ℓ) u(·, t)` (`sder`, the derivative of `a`), and
`e = u_t − a'`. Testing the equation with `e`:

* `integral_sder_mul_e`: `∫∫ a' e = 0`;
* `integral_e_sq_le`: `∫∫ e² ≤ ∫∫ (c + ℓ) u e` (uses `∫∫ u_t Δu ≤ 0`, `TimeReg`);
* `integral_savg_mul_e`: `∫∫ a e = 0`;
* `integral_e_sq_le_est`: for a smooth `g` with `g(·, 0) = g(·, 1)`, `|c − g| ≤ δ`, `|g| ≤ B₀`,
  `|∂_t g| ≤ B₁`: `∫∫ e² ≤ δ √A √E + (B₁ √A + B₀ √A') √P + 2M √P √E` with `E = ∫∫ e²`,
  `A = ∫∫ a²`, `A' = ∫∫ a'²`, `P = ∫∫ (u − a)²` (`∫∫ g a e = −∫∫ (g_t a + g a') (u − a)` by two
  weighted time integrations by parts, `TimeWeight`).

Since `P = O(d⁻²) ∫∫ u²` (`Energy.dev_bound`), this gives `‖u_t − a'‖ → 0` relative to `‖u‖`
as `d → ∞` for merely continuous `c` (the time derivative `c_t` is not used).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.integral_e_sq_le_est`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- `a'(t) = ⨍_Ω (c + ℓ) u(·, t)`, the derivative of the spatial average. -/
@[expose] def sder (Ω : Set E) (c : E × ℝ → ℝ) (ℓ : ℝ) (u : E × ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ x in Ω, (c (x, t) + ℓ) * u (x, t)) / volume.real Ω

/-- **Cauchy–Schwarz on the cylinder** with a bounded continuous weight:
`|∫∫ w f g| ≤ B √(∫∫ f²) √(∫∫ g²)`. -/
theorem abs_integral_weight_mul_le {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w f g : E × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hwc : ContinuousOn w (closure Ω ×ˢ Icc 0 1))
    (hw : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |w X| ≤ B)
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1)))
    (hg : MemLp g 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X * f X * g X| ≤
      B * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X ^ 2) * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X ^ 2) := by
  have hwf := memLp_contOn_mul hΩo hΩb hwc hf
  have hCS := sq_integral_mul_le hwf.integrable_sq hg.integrable_sq (hwf.integrable_mul hg)
  have hcyl : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hle : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (w X * f X) ^ 2 ≤
      B ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X ^ 2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hwf.integrable_sq (hf.integrable_sq.const_mul _) hcyl
      fun X hX => ?_
    have h1 := hw X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have h2 : w X ^ 2 ≤ B ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hF0 : 0 ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have h3 := Real.abs_le_sqrt (hCS.trans (mul_le_mul_of_nonneg_right hle
    (integral_nonneg fun _ => sq_nonneg _)))
  rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hB] at h3
  simpa only [mul_assoc] using h3

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem continuousOn_sder (hu : PerData Ω O u Du uxx ut) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (ℓ : ℝ) :
    ContinuousOn (sder Ω c ℓ u) (Icc 0 1) :=
  (continuousOn_spaceInt hu.isOpen hu.bdd ((hcc.add continuousOn_const).mul hu.cont)).div_const _

/-- `a' = sder` is the derivative of `a = savg` on `(0, 1)`. -/
theorem savg_hasDerivAt (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X) :
    ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (savg Ω u) (sder Ω c ℓ u t) t := fun t ht => by
  have h1 := (mass_hasDerivAt hΩ hu hpos hcc heq t ht).div_const (volume.real Ω)
  refine h1.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact savg_eq Ω u s

theorem savg_zero_eq_one (hu : PerData Ω O u Du uxx ut) : savg Ω u 0 = savg Ω u 1 := by
  rw [savg_eq, savg_eq, setIntegral_congr_fun hu.isOpen.measurableSet fun x hx => hu.per x hx]

/-- A function continuous on `Ω̄ × [0, 1]` is in `L²(Ω × (0, 1))`. -/
theorem memLp_two_of_contOn (hu : PerData Ω O u Du uxx ut) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1)) :
    MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := by
  have := hu.isFiniteMeasure
  have h := memLp_contOn_mul hu.isOpen hu.bdd hf (q := 2) (memLp_const (1 : ℝ))
  simpa only [mul_one] using h

/-- Integrability of `w f` for `w` continuous on `Ω̄ × [0, 1]` and `f ∈ L²`. -/
theorem integrableOn_contOn_mul (hu : PerData Ω O u Du uxx ut) {w f : E × ℝ → ℝ}
    (hw : ContinuousOn w (closure Ω ×ˢ Icc 0 1))
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    IntegrableOn (fun X => w X * f X) (Ω ×ˢ Ioo (0 : ℝ) 1) := by
  have := hu.isFiniteMeasure
  exact memLp_one_iff_integrable.1 ((memLp_contOn_mul hu.isOpen hu.bdd hw hf).mono_exponent
    (by norm_num))

/-- Fubini for a time weight: `∫∫ w(t) f = ∫_0^1 w(t) ∫_Ω f(·, t)`. -/
theorem integral_tweight_mul {w : ℝ → ℝ} {f : E × ℝ → ℝ}
    (hf : IntegrableOn (fun X => w X.2 * f X) (Ω ×ˢ Ioo (0 : ℝ) 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X.2 * f X = ∫ t in (0 : ℝ)..1, w t * ∫ x in Ω, f (x, t) := by
  rw [integral_cyl_interval hf]
  exact intervalIntegral.integral_congr fun t _ => by
    simp only
    exact integral_const_mul _ _

theorem continuousOn_sder' (hu : PerData Ω O u Du uxx ut) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (ℓ : ℝ) :
    ContinuousOn (fun X : E × ℝ => sder Ω c ℓ u X.2) (closure Ω ×ˢ Icc 0 1) :=
  (continuousOn_sder hu hcc ℓ).comp continuous_snd.continuousOn fun _ hX => hX.2

theorem continuousOn_savg' (hu : PerData Ω O u Du uxx ut) :
    ContinuousOn (fun X : E × ℝ => savg Ω u X.2) (closure Ω ×ˢ Icc 0 1) :=
  (continuousOn_savg hu.isOpen hu.bdd hu.cont).comp continuous_snd.continuousOn fun _ hX => hX.2

theorem volume_real_ne_zero (hΩ : IsSmoothConnectedDomain Ω) : volume.real Ω ≠ 0 :=
  (ENNReal.toReal_pos (hΩ.isOpen.measure_ne_zero volume hΩ.nonempty)
    hΩ.isBounded.measure_lt_top.ne).ne'

/-- `∫_Ω (c + ℓ) u(·, t) = |Ω| a'(t)`. -/
theorem integral_eq_mul_sder (hΩ : IsSmoothConnectedDomain Ω) (c : E × ℝ → ℝ) (ℓ : ℝ)
    (u : E × ℝ → ℝ) (t : ℝ) :
    ∫ x in Ω, (c (x, t) + ℓ) * u (x, t) = volume.real Ω * sder Ω c ℓ u t := by
  rw [sder, mul_div_cancel₀ _ (volume_real_ne_zero hΩ)]

/-- `∫_Ω u(·, t) = |Ω| a(t)`. -/
theorem integral_eq_mul_savg (hΩ : IsSmoothConnectedDomain Ω) (u : E × ℝ → ℝ) (t : ℝ) :
    ∫ x in Ω, u (x, t) = volume.real Ω * savg Ω u t := by
  rw [savg_eq, mul_div_cancel₀ _ (volume_real_ne_zero hΩ)]

section Equation

variable (hΩ : IsSmoothConnectedDomain Ω) (hu : PerData Ω O u Du uxx ut)
  (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < u X) {c : E × ℝ → ℝ}
  (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
  (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
    ut X - ∑ i, d * uxx i i X - c X * u X = ℓ * u X)
include hΩ hu hcc heq

/-- `∫∫ w(t) u_t = ∫∫ w(t) (c + ℓ) u` for `w` continuous on `[0, 1]` (the Laplacian term
vanishes by the Neumann condition). -/
theorem integral_tweight_t {w : ℝ → ℝ} (hw : ContinuousOn w (Icc 0 1)) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X.2 * ut X =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X.2 * ((c X + ℓ) * u X) := by
  have hwc : ContinuousOn (fun X : E × ℝ => w X.2) (closure Ω ×ˢ Icc 0 1) :=
    hw.comp continuous_snd.continuousOn fun _ hX => hX.2
  have hL : MemLp (fun X => ∑ i, uxx i i X) 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    memLp_finsetSum _ fun i _ => hu.memLp_xx 2 (by norm_num) (by norm_num) i i
  have hG := hu.integral_mul_lap_eq hΩ (v := fun X => w X.2) (Dv := fun _ => 0) hwc
    continuousOn_const fun X _ => hasFDerivAt_const (w X.2) X.1
  simp only [zero_apply, zero_mul, Finset.sum_const_zero, integral_zero,
    neg_zero] at hG
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), w X.2 * ut X =
      d * (w X.2 * ∑ i, uxx i i X) + w X.2 * ((c X + ℓ) * u X) := by
    filter_upwards [heq] with X hX
    rw [← Finset.mul_sum] at hX
    linear_combination (w X.2) * hX
  have hI2 : IntegrableOn (fun X => w X.2 * ((c X + ℓ) * u X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hwc.mul ((hcc.add continuousOn_const).mul hu.cont))
  rw [integral_congr_ae hae, integral_add ((integrableOn_contOn_mul hu hwc hL).const_mul d) hI2,
    integral_const_mul, hG, mul_zero, zero_add]

/-- **`∫∫ a' e = 0`** for `e = u_t − a'`. -/
theorem integral_sder_mul_e :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, sder Ω c ℓ u X.2 * (ut X - sder Ω c ℓ u X.2) = 0 := by
  have hsc' := continuousOn_sder' hu hcc ℓ
  have hI1 : IntegrableOn (fun X => sder Ω c ℓ u X.2 * ut X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu hsc' hu.memLp_t
  have hI2 : IntegrableOn (fun X => sder Ω c ℓ u X.2 * sder Ω c ℓ u X.2)
      (Ω ×ˢ Ioo (0 : ℝ) 1) := integrableOn_cyl_of_continuousOn hu.bdd (hsc'.mul hsc')
  have hI3 : IntegrableOn (fun X => sder Ω c ℓ u X.2 * ((c X + ℓ) * u X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hsc'.mul ((hcc.add continuousOn_const).mul hu.cont))
  have e1 := integral_tweight_t hΩ hu hcc heq (continuousOn_sder hu hcc ℓ)
  simp only [mul_sub]
  rw [integral_sub hI1 hI2, e1, integral_tweight_mul hI3,
    integral_tweight_mul (f := fun X => sder Ω c ℓ u X.2) hI2]
  refine sub_eq_zero.2 (intervalIntegral.integral_congr fun t _ => ?_)
  simp only [integral_eq_mul_sder hΩ, setIntegral_const, smul_eq_mul]

/-- **`∫∫ e² ≤ ∫∫ (c + ℓ) u e`** for `e = u_t − a'` (testing the equation with `e`). -/
theorem integral_e_sq_le (hd : 0 < d) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ut X - sder Ω c ℓ u X.2) ^ 2 ≤
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * (ut X - sder Ω c ℓ u X.2) := by
  have := hu.isFiniteMeasure
  have hsc' := continuousOn_sder' hu hcc ℓ
  set s' : E × ℝ → ℝ := fun X => sder Ω c ℓ u X.2 with hs'
  set e : E × ℝ → ℝ := fun X => ut X - s' X with he
  set L : E × ℝ → ℝ := fun X => ∑ i, uxx i i X with hLdef
  have hL : MemLp L 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    memLp_finsetSum _ fun i _ => hu.memLp_xx 2 (by norm_num) (by norm_num) i i
  have hs2 : MemLp s' 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := memLp_two_of_contOn hu hsc'
  have he2 : MemLp e 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := hu.memLp_t.sub hs2
  have hcu : ContinuousOn (fun X => (c X + ℓ) * u X) (closure Ω ×ˢ Icc 0 1) :=
    (hcc.add continuousOn_const).mul hu.cont
  -- `∫∫ s' L = 0`
  have hG := hu.integral_mul_lap_eq hΩ (v := s') (Dv := fun _ => 0) hsc'
    continuousOn_const fun X _ => hasFDerivAt_const (s' X) X.1
  simp only [zero_apply, zero_mul, Finset.sum_const_zero, integral_zero, neg_zero] at hG
  -- the equation tested with `e`
  have hae : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)), ut X * e X =
      d * (L X * e X) + (c X + ℓ) * u X * e X := by
    filter_upwards [heq] with X hX
    rw [← Finset.mul_sum] at hX
    simp only [hLdef]
    linear_combination (e X) * hX
  have hIue : IntegrableOn (fun X => ut X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hu.memLp_t.integrable_mul he2
  have hILe : IntegrableOn (fun X => L X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) := hL.integrable_mul he2
  have hIce : IntegrableOn (fun X => (c X + ℓ) * u X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu hcu he2
  have hIse : IntegrableOn (fun X => s' X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu hsc' he2
  have hE1 := integral_sder_mul_e hΩ hu hcc heq
  -- `∫∫ e² = ∫∫ u_t e`
  have h1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, e X ^ 2 = ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ut X * e X := by
    have e2 : (fun X => e X ^ 2) = fun X => ut X * e X - s' X * e X := by
      funext X; simp only [he]; ring
    rw [e2, integral_sub hIue hIse]
    have : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, s' X * e X = 0 := hE1
    rw [this, sub_zero]
  -- `∫∫ L e = ∫∫ u_t L ≤ 0`
  have h2 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, L X * e X ≤ 0 := by
    have hIuL : IntegrableOn (fun X => ut X * L X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
      hu.memLp_t.integrable_mul hL
    have hIsL : IntegrableOn (fun X => s' X * L X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
      integrableOn_contOn_mul hu hsc' hL
    have e3 : (fun X => L X * e X) = fun X => ut X * L X - s' X * L X := by
      funext X; simp only [he]; ring
    rw [e3, integral_sub hIuL hIsL]
    have h4 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, s' X * L X = 0 := hG
    rw [h4, sub_zero]
    exact PerData.integral_t_mul_lap_nonpos hΩ hu
  rw [h1, integral_congr_ae hae, integral_add (hILe.const_mul d) hIce, integral_const_mul]
  nlinarith

include hpos in
/-- **`∫∫ a e = 0`** for `e = u_t − a'`. -/
theorem integral_savg_mul_e :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω u X.2 * (ut X - sder Ω c ℓ u X.2) = 0 := by
  have hac := continuousOn_savg hu.isOpen hu.bdd hu.cont
  have hsc := continuousOn_sder hu hcc ℓ
  have hD := savg_hasDerivAt hΩ hu hpos hcc heq
  have hW := PerData.integral_tweight hu hac hsc hD (savg_zero_eq_one hu)
  have hac' := continuousOn_savg' hu
  have hsc' := continuousOn_sder' hu hcc ℓ
  have hI1 : IntegrableOn (fun X => savg Ω u X.2 * ut X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu hac' hu.memLp_t
  have hI2 : IntegrableOn (fun X => sder Ω c ℓ u X.2 * u X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hsc'.mul hu.cont)
  have hI3 : IntegrableOn (fun X => savg Ω u X.2 * sder Ω c ℓ u X.2) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hac'.mul hsc')
  rw [integral_add hI1 hI2] at hW
  simp only [mul_sub]
  rw [integral_sub hI1 hI3]
  have h1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω u X.2 * ut X =
      -∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, sder Ω c ℓ u X.2 * u X := by linarith
  rw [h1, integral_tweight_mul hI2, integral_tweight_mul (f := fun X => sder Ω c ℓ u X.2) hI3]
  simp only [integral_eq_mul_savg hΩ, setIntegral_const, smul_eq_mul]
  -- `∫_0^1 a a' = 0`
  have hF : ∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt (fun s => savg Ω u s ^ 2 / 2)
      (savg Ω u t * sder Ω c ℓ u t) t := fun t ht => by
    convert ((hD t ht).pow 2).div_const 2 using 1
    ring
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (f := fun s => savg Ω u s ^ 2 / 2) ((hac.pow 2).div_const _) hF
    ((hac.mul hsc).intervalIntegrable_of_Icc zero_le_one)
  rw [← savg_zero_eq_one hu, sub_self] at hFTC
  have e1 : ∫ t in (0 : ℝ)..1, sder Ω c ℓ u t * (volume.real Ω * savg Ω u t) =
      volume.real Ω * ∫ t in (0 : ℝ)..1, savg Ω u t * sder Ω c ℓ u t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have e2 : ∫ t in (0 : ℝ)..1, savg Ω u t * (volume.real Ω * sder Ω c ℓ u t) =
      volume.real Ω * ∫ t in (0 : ℝ)..1, savg Ω u t * sder Ω c ℓ u t := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by ring
  rw [e1, e2, hFTC]
  ring

include hpos in
/-- **The time estimate**: for a smooth `g` with `g(·, 0) = g(·, 1)`, `|c − g| ≤ δ`, `|g| ≤ B₀`,
`|∂_t g| ≤ B₁` on `Ω̄ × [0, 1]`, and `e = u_t − a'`:
`∫∫ e² ≤ δ √A √E + (B₁ √A + B₀ √A') √P + 2M √P √E`. -/
theorem integral_e_sq_le_est (hd : 0 < d) {M : ℝ}
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) {g : E × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg01 : ∀ x ∈ Ω, g (x, 0) = g (x, 1)) {δ B₀ B₁ : ℝ} (hδ0 : 0 ≤ δ)
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hδ : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X - g X| ≤ δ)
    (hg0 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |g X| ≤ B₀)
    (hg1 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |fderiv ℝ g X ((0 : E), (1 : ℝ))| ≤ B₁) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ut X - sder Ω c ℓ u X.2) ^ 2 ≤
      δ * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω u X.2 ^ 2) *
          √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ut X - sder Ω c ℓ u X.2) ^ 2) +
        (B₁ * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω u X.2 ^ 2) +
          B₀ * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, sder Ω c ℓ u X.2 ^ 2)) *
          √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2) +
        2 * M * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (u X - savg Ω u X.2) ^ 2) *
          √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ut X - sder Ω c ℓ u X.2) ^ 2) := by
  have := hu.isFiniteMeasure
  have hΩo := hu.isOpen
  have hΩb := hu.bdd
  set a : E × ℝ → ℝ := fun X => savg Ω u X.2 with ha
  set s' : E × ℝ → ℝ := fun X => sder Ω c ℓ u X.2 with hs
  set e : E × ℝ → ℝ := fun X => ut X - s' X with he
  set r : E × ℝ → ℝ := fun X => u X - a X with hr
  set gt : E × ℝ → ℝ := fun X => fderiv ℝ g X ((0 : E), (1 : ℝ)) with hgt
  have hac : ContinuousOn a (closure Ω ×ˢ Icc 0 1) := continuousOn_savg' hu
  have hsc : ContinuousOn s' (closure Ω ×ˢ Icc 0 1) := continuousOn_sder' hu hcc ℓ
  have hrc : ContinuousOn r (closure Ω ×ˢ Icc 0 1) := hu.cont.sub hac
  have hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1) := hg.continuous.continuousOn
  have hgtc : ContinuousOn gt (closure Ω ×ˢ Icc 0 1) :=
    ((hg.continuous_fderiv (by simp)).clm_apply continuous_const).continuousOn
  have ha2 : MemLp a 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := memLp_two_of_contOn hu hac
  have hs2 : MemLp s' 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := memLp_two_of_contOn hu hsc
  have hr2 : MemLp r 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := memLp_two_of_contOn hu hrc
  have he2 : MemLp e 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) := hu.memLp_t.sub hs2
  have hcl : ContinuousOn (fun X => c X + ℓ) (closure Ω ×ˢ Icc 0 1) :=
    hcc.add continuousOn_const
  -- step 1
  have h1 := integral_e_sq_le hΩ hu hcc heq hd
  -- step 2: splitting `(c + ℓ) u e`
  have hI1 : IntegrableOn (fun X => (c X - g X) * a X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu ((hcc.sub hgc).mul hac) he2
  have hI2 : IntegrableOn (fun X => g X * a X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu (hgc.mul hac) he2
  have hI3 : IntegrableOn (fun X => ℓ * (a X * e X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (integrableOn_contOn_mul hu hac he2).const_mul ℓ
  have hI4 : IntegrableOn (fun X => (c X + ℓ) * r X * e X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_contOn_mul hu (hcl.mul hrc) he2
  have hsplit : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * e X =
      (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - g X) * a X * e X) +
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * a X * e X) +
        ℓ * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, a X * e X) +
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * r X * e X := by
    have i12 : IntegrableOn (fun X => (c X - g X) * a X * e X + g X * a X * e X)
        (Ω ×ˢ Ioo (0 : ℝ) 1) := hI1.add hI2
    have i123 : IntegrableOn (fun X => (c X - g X) * a X * e X + g X * a X * e X +
        ℓ * (a X * e X)) (Ω ×ˢ Ioo (0 : ℝ) 1) := i12.add hI3
    have e0 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * e X =
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ((c X - g X) * a X * e X + g X * a X * e X +
          ℓ * (a X * e X) + (c X + ℓ) * r X * e X) :=
      integral_congr_ae (Eventually.of_forall fun X => by simp only [hr]; ring)
    rw [e0, integral_add i123 hI4, integral_add i12 hI3, integral_add hI1 hI2,
      integral_const_mul]
  have hE3 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, a X * e X = 0 := integral_savg_mul_e hΩ hu hpos hcc heq
  -- step 3: `∫∫ g a e = −∫∫ g_t a r − ∫∫ g a' r`
  have hD := savg_hasDerivAt hΩ hu hpos hcc heq
  have hgs : ∀ X : E × ℝ, HasDerivAt (fun s => g (X.1, s)) (gt X) X.2 := fun X => by
    have h1 : HasDerivAt (fun s : ℝ => ((X.1 : E), s)) ((0 : E), (1 : ℝ)) X.2 :=
      HasDerivAt.prodMk (hasDerivAt_const _ _) (hasDerivAt_id _)
    exact (hg.differentiable (by simp) (X.1, X.2)).hasFDerivAt.comp_hasDerivAt X.2 h1
  have hW1 := PerData.integral_weight hu (W := fun X => g X * a X)
    (Wt := fun X => gt X * a X + g X * s' X) (hgc.mul hac)
    ((hgtc.mul hac).add (hgc.mul hsc)) (fun X hX => (hgs X).mul (hD X.2 hX.2))
    fun x hx => by simp only [ha, hg01 x hx, savg_zero_eq_one hu]
  have hW2 := integral_weight_time hΩo hΩb hu.hO (L := fun _ => (1 : ℝ)) (Lt := fun _ => 0)
    (W := fun X => g X * a X ^ 2) (Wt := fun X => gt X * a X ^ 2 + g X * (2 * a X * s' X))
    (hasWeakLineDerivOn_const 1) continuousOn_const (memLp_const 0) (hgc.mul (hac.pow 2))
    ((hgtc.mul (hac.pow 2)).add (hgc.mul ((continuousOn_const.mul hac).mul hsc)))
    (fun X hX => by
      have h2 := (hgs X).mul ((hD X.2 hX.2).pow 2)
      simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
      convert h2 using 1)
    fun x hx => by simp only [ha, hg01 x hx, savg_zero_eq_one hu]
  simp only [mul_zero, zero_add, mul_one] at hW2
  have hJ1 : IntegrableOn (fun X => gt X * a X * r X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hgtc.mul hac).mul hrc)
  have hJ2 : IntegrableOn (fun X => g X * s' X * r X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hgc.mul hsc).mul hrc)
  have hK1 : IntegrableOn (fun X => g X * a X * ut X + (gt X * a X + g X * s' X) * u X)
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (integrableOn_contOn_mul hu (hgc.mul hac) hu.memLp_t).add
      (integrableOn_cyl_of_continuousOn hΩb (((hgtc.mul hac).add (hgc.mul hsc)).mul hu.cont))
  have hK2 : IntegrableOn (fun X => gt X * a X ^ 2 + g X * (2 * a X * s' X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hΩb ((hgtc.mul (hac.pow 2)).add
      (hgc.mul ((continuousOn_const.mul hac).mul hsc)))
  have h3 : (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * a X * e X) =
      -(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, gt X * a X * r X) -
        ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * s' X * r X := by
    have h4 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        (g X * a X * e X + gt X * a X * r X + g X * s' X * r X) = 0 := by
      have e5 : (fun X => g X * a X * e X + gt X * a X * r X + g X * s' X * r X) =
          fun X => (g X * a X * ut X + (gt X * a X + g X * s' X) * u X) -
            (gt X * a X ^ 2 + g X * (2 * a X * s' X)) := by
        funext X; simp only [he, hr]; ring
      rw [e5, integral_sub hK1 hK2]
      have hW1' : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
          (g X * a X * ut X + (gt X * a X + g X * s' X) * u X) = 0 := hW1
      rw [hW1', hW2, sub_zero]
    have i21 : IntegrableOn (fun X => g X * a X * e X + gt X * a X * r X)
        (Ω ×ˢ Ioo (0 : ℝ) 1) := hI2.add hJ1
    rw [integral_add i21 hJ2, integral_add hI2 hJ1] at h4
    linarith
  -- step 4: the bounds
  have b1 := abs_integral_weight_mul_le hΩo hΩb (w := fun X => c X - g X) hδ0 (hcc.sub hgc) hδ
    ha2 he2
  have b2 := abs_integral_weight_mul_le hΩo hΩb hB₁ hgtc hg1 ha2 hr2
  have b3 := abs_integral_weight_mul_le hΩo hΩb hB₀ hgc hg0 hs2 hr2
  have hM2 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X + ℓ| ≤ 2 * M := fun X hX =>
    (abs_add_le _ _).trans (by linarith [hM X hX])
  have hM0 : 0 ≤ 2 * M := by linarith [(abs_nonneg ℓ).trans hℓ]
  have b4 := abs_integral_weight_mul_le hΩo hΩb hM0 hcl hM2 hr2 he2
  have h5 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * u X * e X ≤
      |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - g X) * a X * e X| +
        |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, gt X * a X * r X| +
        |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * s' X * r X| +
        |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * r X * e X| := by
    rw [hsplit, h3, hE3, mul_zero, add_zero]
    have := le_abs_self (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - g X) * a X * e X)
    have := neg_abs_le (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, gt X * a X * r X)
    have := neg_abs_le (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, g X * s' X * r X)
    have := le_abs_self (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X + ℓ) * r X * e X)
    linarith
  have h6 := h1.trans h5
  simp only [ha, hs, he, hr] at b1 b2 b3 b4 h6
  linarith

end Equation

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
