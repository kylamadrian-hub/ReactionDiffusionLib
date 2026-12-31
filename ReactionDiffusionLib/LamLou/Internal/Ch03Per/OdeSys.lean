/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SysPicard
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Linear ODE systems with continuous coefficients (internal)

For `B : ℝ → Matrix (Fin K) (Fin K) ℝ` continuous and `y ∈ ℝ^K`, the Picard iterates
`h_0 = y`, `h_{n+1}(t) = y + ∫₀ᵗ B(s) h_n(s) ds` converge uniformly on `[0, b]`
(`‖h_{n+1} − h_n‖ ≤ ‖y‖ (L b)^{n+1}/(n+1)!`) to a continuous solution of the integral equation
`h(t) = y + ∫₀ᵗ B(s) h(s) ds`, hence `h' = B h` on `(0, b)` (`exists_ode_sol`). If `B ≥ 0`
entrywise and `y ≥ 0`, then `h ≥ y` on `[0, b]`. This is the case `N = 0` of the cooperative
system (3.9) (the domain is a point).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Per.exists_ode_sol`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Per

open MeasureTheory Set Filter Topology Matrix

variable {K : ℕ}

/-- The Picard iterates. -/
def picardSeq (B : ℝ → Matrix (Fin K) (Fin K) ℝ) (y : Fin K → ℝ) : ℕ → ℝ → Fin K → ℝ
  | 0 => fun _ => y
  | n + 1 => fun t => y + ∫ s in (0 : ℝ)..t, B s *ᵥ picardSeq B y n s

theorem norm_mulVec_le {B : Matrix (Fin K) (Fin K) ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ k l, |B k l| ≤ M) (v : Fin K → ℝ) : ‖B *ᵥ v‖ ≤ K * M * ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
  rw [Real.norm_eq_abs]
  exact abs_coupling_le hM hB (fun l => (Real.norm_eq_abs _).symm ▸ norm_le_pi_norm v l) k

theorem continuous_picardSeq {B : ℝ → Matrix (Fin K) (Fin K) ℝ} (hB : Continuous B)
    (y : Fin K → ℝ) (n : ℕ) : Continuous (picardSeq B y n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hc : Continuous fun s => B s *ᵥ picardSeq B y n s := by
      refine continuous_pi fun k => ?_
      simp only [Matrix.mulVec, dotProduct]
      fun_prop
    exact continuous_const.add (intervalIntegral.continuous_primitive
      (fun a b => hc.intervalIntegrable a b) 0)

/-- **Linear ODE systems.** See the module docstring. -/
theorem exists_ode_sol {B : ℝ → Matrix (Fin K) (Fin K) ℝ} (hB : Continuous B) (y : Fin K → ℝ)
    {b : ℝ} :
    ∃ h : ℝ → Fin K → ℝ, ContinuousOn h (Icc 0 b) ∧
      (∀ t ∈ Icc 0 b, h t = y + ∫ s in (0 : ℝ)..t, B s *ᵥ h s) ∧
      ((∀ s ∈ Icc 0 b, ∀ k l, 0 ≤ B s k l) → (∀ k, 0 ≤ y k) → ∀ t ∈ Icc 0 b, ∀ k, y k ≤ h t k) := by
  -- bounds for `B` on `[0, b]`
  have hBe : ∀ k l, ContinuousOn (fun s => B s k l) (Icc 0 b) := fun k l =>
    ((continuous_apply l).comp ((continuous_apply k).comp hB)).continuousOn
  choose Mkl hMkl using fun k l => isCompact_Icc.exists_bound_of_continuousOn (hBe k l)
  set M : ℝ := ∑ k, ∑ l, |Mkl k l| with hMdef
  have hM0 : 0 ≤ M := by positivity
  have hMb : ∀ s ∈ Icc 0 b, ∀ k l, |B s k l| ≤ M := by
    intro s hs k l
    have h0 := hMkl k l s hs
    rw [Real.norm_eq_abs] at h0
    have h2 : |Mkl k l| ≤ ∑ l', |Mkl k l'| :=
      Finset.single_le_sum (f := fun l' => |Mkl k l'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ l)
    have h3 : ∑ l', |Mkl k l'| ≤ M :=
      Finset.single_le_sum (f := fun k' => ∑ l', |Mkl k' l'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [le_abs_self (Mkl k l)]
  set L : ℝ := K * M with hLdef
  have hL0 : 0 ≤ L := by positivity
  have hBv : ∀ s ∈ Icc 0 b, ∀ v, ‖B s *ᵥ v‖ ≤ L * ‖v‖ := fun s hs v =>
    norm_mulVec_le hM0 (hMb s hs) v
  set P := picardSeq B y with hP
  have hPc := continuous_picardSeq hB y
  have hcont : ∀ n, Continuous fun s => B s *ᵥ P n s := fun n => by
    refine continuous_pi fun k => ?_
    simp only [Matrix.mulVec, dotProduct]
    have := hPc n
    fun_prop
  have hPS : ∀ n t, P (n + 1) t = y + ∫ s in (0 : ℝ)..t, B s *ᵥ P n s := fun n t => rfl
  -- the differences
  have hdiff : ∀ n, ∀ t ∈ Icc 0 b,
      ‖P (n + 1) t - P n t‖ ≤ ‖y‖ * (L * t) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro t ht
      have e : P (0 + 1) t - P 0 t = ∫ s in (0 : ℝ)..t, B s *ᵥ y := by
        rw [hPS]; simp [hP, picardSeq]
      rw [e]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := fun s => B s *ᵥ y)
        (g := fun _ => L * ‖y‖) ht.1 (Eventually.of_forall fun s hs =>
          hBv s ⟨hs.1.le, hs.2.trans ht.2⟩ y) (intervalIntegrable_const (μ := volume))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
      linarith
    | succ n ih =>
      intro t ht
      have e : P (n + 1 + 1) t - P (n + 1) t =
          ∫ s in (0 : ℝ)..t, B s *ᵥ (P (n + 1) s - P n s) := by
        rw [hPS (n + 1), hPS n, add_sub_add_left_eq_sub,
          ← intervalIntegral.integral_sub ((hcont _).intervalIntegrable _ _)
            ((hcont _).intervalIntegrable _ _)]
        congr 1
        funext s
        rw [Matrix.mulVec_sub]
      rw [e]
      set c : ℝ := ‖y‖ * L ^ (n + 1) / ((n + 1).factorial : ℝ) with hc
      have h1 := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => B s *ᵥ (P (n + 1) s - P n s)) (g := fun s => L * (c * s ^ (n + 1)))
        ht.1 (Eventually.of_forall fun s hs => by
          have hs' : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.trans ht.2⟩
          refine (hBv s hs' _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
          refine (ih s hs').trans (le_of_eq ?_)
          rw [hc, mul_pow]; ring)
        (Continuous.intervalIntegrable (μ := volume) (by fun_prop) _ _)
      refine h1.trans (le_of_eq ?_)
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
        hc, Nat.factorial_succ (n + 1)]
      push_cast
      field_simp
      ring
  -- summability and the limit
  set d : ℕ → ℝ := fun n => ‖y‖ * (L * b) ^ (n + 1) / ((n + 1).factorial : ℝ) with hd
  have hdsum : Summable d := by
    have := (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (L * b))
    simpa [hd, mul_div_assoc] using this.mul_left ‖y‖
  have hdle : ∀ n, ∀ t ∈ Icc 0 b, dist (P n t) (P (n + 1) t) ≤ d n := by
    intro n t ht
    rw [dist_comm, dist_eq_norm]
    refine (hdiff n t ht).trans ?_
    simp only [hd]
    gcongr
    · exact mul_nonneg hL0 ht.1
    · exact ht.2
  set h : ℝ → Fin K → ℝ := fun t => limUnder atTop (fun n => P n t) with hh
  have hlim : ∀ t ∈ Icc 0 b, Tendsto (fun n => P n t) atTop (𝓝 (h t)) := fun t ht =>
    (cauchySeq_of_dist_le_of_summable d (fun n => hdle n t ht) hdsum).tendsto_limUnder
  set τ : ℕ → ℝ := fun n => ∑' m, d (m + n) with hτ
  have hτ0 : Tendsto τ atTop (𝓝 0) := tendsto_sum_nat_add d
  have hunif : ∀ n, ∀ t ∈ Icc 0 b, dist (P n t) (h t) ≤ τ n := by
    intro n t ht
    have := dist_le_tsum_of_dist_le_of_tendsto d (fun m => hdle m t ht) hdsum (hlim t ht) n
    simpa [hτ, add_comm] using this
  have hhc : ContinuousOn h (Icc 0 b) := by
    refine TendstoUniformlyOn.continuousOn (F := P) (p := atTop) ?_
      (Eventually.frequently (Eventually.of_forall fun n => (hPc n).continuousOn))
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hτ0.eventually (gt_mem_nhds hε)] with n hn t ht
    rw [dist_comm]
    exact (hunif n t ht).trans_lt hn
  refine ⟨h, hhc, fun t ht => ?_, fun hBn hy t ht k => ?_⟩
  · -- the integral equation
    have hint : IntervalIntegrable (fun s => B s *ᵥ h s) volume 0 t := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le ht.1]
      refine continuousOn_pi.2 fun k => ?_
      simp only [Matrix.mulVec, dotProduct]
      refine continuousOn_finsetSum _ fun l _ => ((hBe k l).mono ?_).mul
        ((continuous_apply l).comp_continuousOn (hhc.mono ?_))
      · exact Icc_subset_Icc_right ht.2
      · exact Icc_subset_Icc_right ht.2
    refine tendsto_nhds_unique ((hlim t ht).comp (tendsto_add_atTop_nat 1)) ?_
    have : Tendsto (fun n => y + ∫ s in (0 : ℝ)..t, B s *ᵥ P n s) atTop
        (𝓝 (y + ∫ s in (0 : ℝ)..t, B s *ᵥ h s)) := by
      refine tendsto_const_nhds.add ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hb0 : Tendsto (fun n => L * t * τ n) atTop (𝓝 0) := by
        simpa using hτ0.const_mul (L * t)
      refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hb0
      rw [← intervalIntegral.integral_sub ((hcont n).intervalIntegrable _ _) hint]
      have h1 := intervalIntegral.norm_integral_le_of_norm_le
        (f := fun s => B s *ᵥ P n s - B s *ᵥ h s) (g := fun _ => L * τ n) ht.1
        (Eventually.of_forall fun s hs => by
          have hs' : s ∈ Icc 0 b := ⟨hs.1.le, hs.2.trans ht.2⟩
          rw [← Matrix.mulVec_sub]
          refine (hBv s hs' _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
          rw [← dist_eq_norm]
          exact hunif n s hs') (intervalIntegrable_const (μ := volume))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
      linarith
    exact this.congr fun n => (hPS n t).symm
  · -- positivity
    have hpos : ∀ n, ∀ t ∈ Icc 0 b, ∀ k, y k ≤ P n t k := by
      intro n
      induction n with
      | zero => intro t _ k; simp [hP, picardSeq]
      | succ n ih =>
        intro t ht k
        have e : (∫ s in (0 : ℝ)..t, B s *ᵥ P n s) k = ∫ s in (0 : ℝ)..t, (B s *ᵥ P n s) k :=
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin K => ℝ) k
            ).intervalIntegral_comp_comm ((hcont n).intervalIntegrable _ _)).symm
        rw [hPS, Pi.add_apply, e]
        refine le_add_of_nonneg_right (intervalIntegral.integral_nonneg ht.1 fun s hs => ?_)
        have hs' : s ∈ Icc 0 b := ⟨hs.1, hs.2.trans ht.2⟩
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_nonneg fun l _ => mul_nonneg (hBn s hs' k l)
          ((hy l).trans (ih s hs' l))
    exact ge_of_tendsto (((continuous_apply k).tendsto _).comp (hlim t ht))
      (Eventually.of_forall fun n => hpos n t ht k)

end ReactionDiffusionLib.LamLou.Internal.Ch03Per

end
