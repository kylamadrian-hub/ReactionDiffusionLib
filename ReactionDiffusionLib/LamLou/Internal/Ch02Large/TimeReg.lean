/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeDiff
public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.BackAvg
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.SliceFTC
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Energy

/-!
# The time-regularity inequality `∫∫ u_t Δu ≤ 0` (internal)

Lam–Lou, Remark 2.2.12 (p. 45). For `u` with `PerData`
(continuous with continuous spatial gradient on `Ω̄ × [0, 1]`, `D²u ∈ L^q`, `u_t ∈ L²`,
periodic, Neumann), formally `∫∫ u_t Δu = −½ ∫_0^1 (d/dt) ∫_Ω |∇u|² = 0`; `PerData` gives no
`∇u_t`, so the inequality is obtained by backward difference quotients:

* `PerData.tendsto_integral_bdq_mul`: `∫∫ v_h g → ∫∫ u_t g` for every `g ∈ L²(Ω × (0, 1))`,
  `v_h` the backward difference quotient (`bdq`): on almost every time line `v_h = A_h u_t`
  (`PerData.ae_sub_eq_integral`), `∫_0^1 g A_h u_t → ∫_0^1 g u_t` (`tendsto_integral_mul_bavg`),
  dominated convergence in `x` with the bound `½ (∫_0^1 g² + ∫_0^1 u_t²)`
  (`integral_bavg_sq_le`);
* `PerData.integral_t_mul_lap_nonpos`: `∫∫ u_t Δu ≤ 0`, from the Green inequality
  `eventually_integral_bdq_lap_le`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.tendsto_integral_bdq_mul`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.PerData.integral_t_mul_lap_nonpos`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

namespace PerData

variable {Ω : Set E} {O : Opens (E × ℝ)} {u : E × ℝ → ℝ} {Du : E × ℝ → E →L[ℝ] ℝ}
  {uxx : Fin N → Fin N → E × ℝ → ℝ} {ut : E × ℝ → ℝ}

theorem restrict_cyl_eq (Ω : Set E) : volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1) =
    (volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]

/-- Almost every time line of an `L²(Ω × (0, 1))` function is in `L²(0, 1)`. -/
theorem ae_memLp_slice {f : E × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    ∀ᵐ x ∂(volume.restrict Ω), MemLp (fun t => f (x, t)) 2 (volume.restrict (Ioc 0 1)) := by
  rw [restrict_cyl_eq] at hf
  have h1 := hf.aestronglyMeasurable.prodMk_left
  have h2 := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).1 hf).prod_right_ae
  have hIoc : volume.restrict (Ioc (0 : ℝ) 1) = volume.restrict (Ioo 0 1) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hIoc]
  exact (memLp_two_iff_integrable_sq hx1).2 hx2

/-- **Backward difference quotients converge weakly to `u_t`**: `∫∫ v_h g → ∫∫ u_t g`. -/
theorem tendsto_integral_bdq_mul (hu : PerData Ω O u Du uxx ut) {g : E × ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    Tendsto (fun h => ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, bdq h u X * g X) (𝓝[>] 0)
      (𝓝 (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ut X * g X)) := by
  have hΩo := hu.isOpen
  have hΩb := hu.bdd
  have := hu.isFiniteMeasure
  have e := restrict_cyl_eq Ω
  -- integrability on the cylinder
  have hT : ∀ h : ℝ, 0 ≤ h → MapsTo (tsh (N := N) h) (closure Ω ×ˢ Icc 0 1)
      (closure Ω ×ˢ Icc 0 1) := fun h h0 => mapsTo_tsh h0
  have hvc : ∀ h : ℝ, 0 ≤ h → ContinuousOn (bdq h u) (closure Ω ×ˢ Icc 0 1) := fun h h0 =>
    (hu.cont.sub (hu.cont.comp (continuous_tsh h).continuousOn (hT h h0))).div_const h
  have hIv : ∀ h : ℝ, 0 ≤ h →
      IntegrableOn (fun X => bdq h u X * g X) (Ω ×ˢ Ioo (0 : ℝ) 1) := fun h h0 =>
    memLp_one_iff_integrable.1 ((memLp_contOn_mul hΩo hΩb (hvc h h0) hg).mono_exponent
      (by norm_num))
  have hIt : IntegrableOn (fun X => ut X * g X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    hu.memLp_t.integrable_mul hg
  have hg2 : IntegrableOn (fun X => g X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) := hg.integrable_sq
  have hut2 : IntegrableOn (fun X => ut X ^ 2) (Ω ×ˢ Ioo (0 : ℝ) 1) := hu.memLp_t.integrable_sq
  -- pass to iterated integrals
  have hcs : ∀ {f : E × ℝ → ℝ}, IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1) →
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X = ∫ x in Ω, ∫ t in (0 : ℝ)..1, f (x, t) :=
    fun hf => integral_cyl_space hf
  have hil : ∀ {f : E × ℝ → ℝ}, IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1) →
      Integrable (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) (volume.restrict Ω) := fun {f} hf => by
    have h1 : Integrable f ((volume.restrict Ω).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [← e]; exact hf
    refine h1.integral_prod_left.congr (ae_of_all _ fun x => ?_)
    simp only
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ), h ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT (by norm_num)
  -- the good time lines
  have hgood : ∀ᵐ x ∂(volume.restrict Ω),
      MemLp (fun t => ut (x, t)) 2 (volume.restrict (Ioc 0 1)) ∧
      MemLp (fun t => g (x, t)) 2 (volume.restrict (Ioc 0 1)) ∧
      ∀ h ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, bdq h u (x, t) = bavg h (fun s => ut (x, s)) t := by
    filter_upwards [ae_memLp_slice hu.memLp_t, ae_memLp_slice hg, ae_sub_eq_integral hu] with
      x hx1 hx2 hx3
    refine ⟨hx1, hx2, fun h hh t ht => ?_⟩
    have hI : IntegrableOn (fun s => ut (x, s)) (Icc 0 1) := (integrableOn_Icc_of_memLp hx1).1
    rw [bavg_eq hI hh.1.le ht, ← hx3.2 t ht, ← hx3.2 _ (max_sub_mem_Icc hh.1.le ht)]
    simp only [bdq, tsh]
    ring
  have hslice : ∀ x, (MemLp (fun t => ut (x, t)) 2 (volume.restrict (Ioc 0 1)) ∧
      MemLp (fun t => g (x, t)) 2 (volume.restrict (Ioc 0 1)) ∧
      ∀ h ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
        bdq h u (x, t) = bavg h (fun s => ut (x, s)) t) →
      ∀ h ∈ Ioo (0 : ℝ) 1, ∫ t in (0 : ℝ)..1, bdq h u (x, t) * g (x, t) =
        ∫ t in (0 : ℝ)..1, g (x, t) * bavg h (fun s => ut (x, s)) t := by
    intro x hx h hh
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le zero_le_one] at ht
    simp only [hx.2.2 h hh t ht, mul_comm]
  have hconv : Tendsto (fun h => ∫ x in Ω, ∫ t in (0 : ℝ)..1, bdq h u (x, t) * g (x, t))
      (𝓝[>] 0) (𝓝 (∫ x in Ω, ∫ t in (0 : ℝ)..1, ut (x, t) * g (x, t))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x => ((∫ t in (0 : ℝ)..1, g (x, t) ^ 2) + ∫ t in (0 : ℝ)..1, ut (x, t) ^ 2) / 2)
      ?_ ?_ (((hil hg2).add (hil hut2)).div_const 2) ?_
    · filter_upwards [hev] with h hh
      exact (hil (hIv h hh.1.le)).aestronglyMeasurable
    · filter_upwards [hev] with h hh
      filter_upwards [hgood] with x hx
      rw [hslice x hx h hh, Real.norm_eq_abs]
      obtain ⟨hI, hI2⟩ := integrableOn_Icc_of_memLp hx.1
      obtain ⟨-, hg2x⟩ := integrableOn_Icc_of_memLp hx.2.1
      have hbc := continuousOn_bavg hI hh.1.le
      have hgi : IntervalIntegrable (fun t => g (x, t) * bavg h (fun s => ut (x, s)) t)
          volume 0 1 :=
        (intervalIntegrable_of_Icc (integrableOn_Icc_of_memLp hx.2.1).1
          (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)).mul_continuousOn
          (by rwa [uIcc_of_le zero_le_one])
      have hCS := abs_integral01_mul_le (hg2x.mono_set Ioc_subset_Icc_self)
        (((hbc.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self)
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1 hgi)
      have hB := integral_bavg_sq_le hI hI2 hh.1 hh.2.le
      set G := ∫ t in (0 : ℝ)..1, g (x, t) ^ 2
      set U := ∫ t in (0 : ℝ)..1, ut (x, t) ^ 2
      have hG0 : 0 ≤ G := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
      have hU0 : 0 ≤ U := intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _
      have h1 : √(∫ t in (0 : ℝ)..1, bavg h (fun s => ut (x, s)) t ^ 2) ≤ √U :=
        Real.sqrt_le_sqrt hB
      have h2 : √G * √U ≤ (G + U) / 2 := by
        nlinarith [sq_nonneg (√G - √U), Real.sq_sqrt hG0, Real.sq_sqrt hU0]
      exact hCS.trans ((mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)).trans h2)
    · filter_upwards [hgood] with x hx
      have h1 := tendsto_integral_mul_bavg hx.1 hx.2.1
      have e2 : ∫ t in (0 : ℝ)..1, g (x, t) * ut (x, t) =
          ∫ t in (0 : ℝ)..1, ut (x, t) * g (x, t) :=
        intervalIntegral.integral_congr fun t _ => by simp only [mul_comm]
      rw [e2] at h1
      refine h1.congr' ?_
      filter_upwards [hev] with h hh
      exact (hslice x hx h hh).symm
  rw [hcs hIt]
  refine hconv.congr' ?_
  filter_upwards [hev] with h hh
  exact (hcs (hIv h hh.1.le)).symm

/-- **`∫∫ u_t Δu ≤ 0`** for `u` with `PerData` (the energy `∫_Ω |∇u|²` is periodic). -/
theorem integral_t_mul_lap_nonpos (hΩ : IsSmoothConnectedDomain Ω)
    (hu : PerData Ω O u Du uxx ut) :
    ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ut X * ∑ i, uxx i i X ≤ 0 := by
  have hg : MemLp (fun X => ∑ i, uxx i i X) 2 (volume.restrict (Ω ×ˢ Ioo 0 1)) :=
    memLp_finsetSum _ fun i _ => hu.memLp_xx 2 (by norm_num) (by norm_num) i i
  have ht := tendsto_integral_bdq_mul hu hg
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [zero_add]
  exact le_of_tendsto ht (eventually_integral_bdq_lap_le hΩ hu hε)

end PerData

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
