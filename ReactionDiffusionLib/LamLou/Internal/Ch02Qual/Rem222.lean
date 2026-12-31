/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicStrongSubsolution
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Ch03Per.SrcClass
public import ReactionDiffusionLib.LamLou.Internal.Ch01Huska.LocalWMP
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSource
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem224

/-!
# Lam–Lou, Remark 2.2.2: the bounds (2.8) (internal)

For the periodic principal eigenvalue `λ₁` of `φ_t − aⁱʲ D_{ij} φ − bⁱ D_i φ − c φ = λ φ`,
`p · ∇φ = 0`, `T = 1`: `−∫_0^1 max c(·, t) dt ≤ λ₁ ≤ −∫_0^1 min c(·, t) dt`.

Lean route (comparison instead of the book's integration, a route deviation): for a smooth
`m : ℝ → ℝ` the function `v = e^{−λ₁ t − ∫_0^t m} φ₁` solves
`v_t − aⁱʲ D_{ij} v − bⁱ D_i v − (c − m) v = 0` (`srcSol_mul`). If `m ≥ max c(·, t)`, the weak
maximum principle (`Ch02Evol.wmp_source`, zero-order coefficient `c − m ≤ 0`) gives
`v(·, 1) ≤ max φ₁(·, 0)`, hence `−λ₁ ≤ ∫_0^1 m` (`upper_core`); if `m ≤ min c(·, t)`, it applies
to `min φ₁(·, 0) − v` and gives `λ₁ ≤ −∫_0^1 m` (`lower_core`). Polynomial approximation
(Weierstrass) of the continuous `t ↦ max c(·, t)`, `t ↦ min c(·, t)` gives (2.8). For `N = 0`
the eigenvalue is explicit, `λ₁ = −∫_0^1 c(0, t) dt` (`rem_2_2_2_dim_zero`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Qual.rem_2_2_2`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Qual

open Set MeasureTheory Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped ContDiff NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-! ### Suprema and infima of slices of a continuous function -/

/-- The supremum over `Ω` equals that over `Ω̄` for a function continuous on the compact `Ω̄`. -/
theorem sSup_image_closure {Ω : Set E} (hK : IsCompact (closure Ω)) (hne : Ω.Nonempty)
    {f : E → ℝ} (hf : ContinuousOn f (closure Ω)) : sSup (f '' closure Ω) = sSup (f '' Ω) := by
  refine le_antisymm (csSup_le (hne.mono subset_closure |>.image f) ?_)
    (csSup_le_csSup (hK.bddAbove_image hf) (hne.image f) (image_mono subset_closure))
  rintro _ ⟨x, hx, rfl⟩
  exact le_sSup_image_of_mem_closure hK hf hx

/-- `t ↦ max_{Ω̄} c(·, t)` is continuous for `c` continuous on `Ω̄ × ℝ`. -/
theorem continuous_sSup_slice {Ω : Set E} (hK : IsCompact (closure Ω)) (hne : Ω.Nonempty)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ)) :
    Continuous fun t => sSup ((fun x => c (x, t)) '' Ω) := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.1 hK
  set f : ℝ → closure Ω → ℝ := fun t y => c (y, t) with hf
  have hfc : Continuous ↿f := by
    refine hc.comp_continuous (by fun_prop) fun z => ⟨z.2.2, mem_univ _⟩
  have h := IsCompact.continuous_sSup (f := f) (isCompact_univ (X := closure Ω)) hfc
  refine h.congr fun t => ?_
  have hsl : ContinuousOn (fun x => c (x, t)) (closure Ω) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, mem_univ _⟩
  rw [← sSup_image_closure hK hne hsl, image_univ]
  congr 1
  ext r
  simp [hf]

/-- `sInf` of an image as `−sSup` of the image of the negative. -/
theorem sInf_image_eq_neg (Ω : Set E) (f : E → ℝ) :
    sInf (f '' Ω) = -sSup ((fun x => -f x) '' Ω) := by
  rw [Real.sInf_def]
  congr 2
  ext r
  simp only [Set.mem_neg, mem_image]
  constructor
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩
  · rintro ⟨x, hx, h⟩; exact ⟨x, hx, by linarith⟩

/-! ### The time-multiplied eigenfunction -/

/-- From a strong solution to a strong subsolution with the same right side. -/
theorem strongSub_of_strongSol {q : ℝ} {Q : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c f u : E × ℝ → ℝ} (h : IsParabolicStrongSolution q Q a b c f u) :
    IsParabolicStrongSubsolution q Q a b c f u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  exact ⟨ut, ux, uxx, hW, heq.mono fun X hX => hX.le⟩

/-- The right side `−g u` moved into the zero-order coefficient. -/
theorem strongSol_shift {q : ℝ} {Q : Set (E × ℝ)} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c g u : E × ℝ → ℝ}
    (h : IsParabolicStrongSolution q Q a b c (fun X => -g X * u X) u) :
    IsParabolicStrongSolution q Q a b (fun X => c X - g X) (fun _ => 0) u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, heq.mono fun X hX => ?_⟩
  rw [sub_mul]
  linarith

/-- The primitive of a smooth function is smooth. -/
theorem contDiff_primitive {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun t => ∫ s in (0 : ℝ)..t, m s) := by
  have hd : ∀ t, HasDerivAt (fun t => ∫ s in (0 : ℝ)..t, m s) (m t) t := fun t =>
    (hm.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  refine contDiff_infty_iff_deriv.2 ⟨fun t => (hd t).differentiableAt, ?_⟩
  rw [show deriv (fun t => ∫ s in (0 : ℝ)..t, m s) = m from funext fun t => (hd t).deriv]
  exact hm

/-- **The time-multiplied eigenfunction.** If `φ` is a periodic strong eigenfunction for `λ`
(`T = 1`, `p⁰ = 0`) and `m` is smooth, `v = e^{−λ t − ∫_0^t m} φ` is a solution of
`v_t − aⁱʲ D_{ij} v − bⁱ D_i v − (c − m(t)) v = 0` with `p · ∇v = 0`. -/
theorem srcSol_mul {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E}
    {c : E × ℝ → ℝ} {lam : ℝ} {φ : E × ℝ → ℝ}
    (hφ : IsPeriodicParabolicStrongSolution Ω 1 a b c p 0 φ (fun X => lam * φ X))
    {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m) :
    Ch03Per.IsSrcSol Ω a b p (fun X => c X - m X.2) 0 0 1 (fun _ => 0)
      (fun X => Real.exp (-lam * X.2 - ∫ s in (0 : ℝ)..X.2, m s) * φ X) := by
  set P : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, m s with hP
  have hPd : ∀ t, HasDerivAt P (m t) t := fun t =>
    (hm.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hPs : ContDiff ℝ ∞ P := contDiff_primitive hm
  set μ : ℝ → ℝ := fun t => Real.exp (-lam * t - P t) with hμ
  have hμs : ContDiff ℝ ∞ μ :=
    Real.contDiff_exp.comp ((contDiff_const.mul contDiff_id).sub hPs)
  have hμd : ∀ t, deriv μ t = (-lam - m t) * μ t := fun t => by
    have h := (((hasDerivAt_id t).const_mul (-lam)).sub (hPd t)).exp
    have h' : HasDerivAt μ (Real.exp (-lam * t - P t) * (-lam * 1 - m t)) t := h
    rw [h'.deriv]
    simp only [hμ]
    ring
  obtain ⟨hs, hsub, hsup, -⟩ := hφ
  have hc := hsub.1
  obtain ⟨D, hDc, hDd, hB⟩ := Ch02Eig.exists_bc_eq_zero hsub hsup Ioc_subset_Icc_self
  refine ⟨(hμs.continuous.comp continuous_snd).continuousOn.mul hc,
    fun Q' hQ'o hQ'c hQ'sub => ?_, ?_⟩
  · have hQ'Q : Q' ⊆ Ω ×ˢ Ioc 0 1 := fun X hX => by
      have := hQ'sub (subset_closure hX)
      exact ⟨this.1, this.2.1, this.2.2.le⟩
    have hQ'I : Q' ⊆ univ ×ˢ Icc 0 1 := fun X hX =>
      ⟨trivial, (hQ'Q hX).2.1.le, (hQ'Q hX).2.2⟩
    have hfin : volume Q' ≠ ⊤ :=
      (hQ'c.measure_lt_top.trans_le' (measure_mono subset_closure)).ne
    have hq : (1 : ℝ) < (N : ℝ) + 2 := by
      have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    have hr : (N : ℝ) + 1 ≤ (N : ℝ) + 2 := by linarith
    have e := Ch02Eig.strongSol_timeMul hQ'I hμs
      (Ch02Evol.strongSol_restrict hQ'Q hfin hr (hs _ hq))
    have e' := Ch02Eig.strongSol_congr_rhs hQ'o.measurableSet
      (g := fun X => -m X.2 * (μ X.2 * φ X)) (fun X _ => by simp only [hμd]; ring) e
    exact strongSol_shift e'
  · refine ⟨fun X => μ X.2 • D X, ?_, fun X hX => ?_, fun X hX => ?_⟩
    · exact (hμs.continuous.comp continuous_snd).continuousOn.smul
        (hDc.mono (prod_mono subset_rfl Ioc_subset_Icc_self))
    · exact (hDd X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩).const_mul (μ X.2)
    · have h1 := hB X hX
      simp only [smul_apply, smul_eq_mul, Pi.zero_apply, zero_mul,
        add_zero] at h1 ⊢
      rw [h1, mul_zero]

/-- A constant `m₀` is a solution with source `−c m₀` (`p⁰ = 0`). -/
theorem srcSol_const {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E}
    {c : E × ℝ → ℝ} {s t : ℝ} (m₀ : ℝ) :
    Ch03Per.IsSrcSol Ω a b p c 0 s t (fun X => -c X * m₀) (fun _ => m₀) := by
  refine ⟨continuousOn_const, fun Q' hQ'o hQ'c _ => ?_, ⟨fun _ => 0, continuousOn_const,
    fun X _ => hasFDerivAt_const _ _, fun X _ => by simp⟩⟩
  have hW := Ch02Evol.isW21pSobolev_time_affine (p := (N : ℝ) + 1) hQ'o
    (hQ'c.isBounded.subset subset_closure) m₀ 0 0
  refine ⟨fun _ => 0, fun _ _ => 0, fun _ _ _ => 0, ?_, Eventually.of_forall fun X => ?_⟩
  · simpa using hW
  · simp

/-- The coefficient bounds of `wmp_source` for the zero-order coefficient `c − m(t)`. -/
theorem coeffBdOn_sub {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E}
    {c : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    {m : ℝ → ℝ} (hm : Continuous m) :
    ∃ lam0 Λ' : ℝ, 0 < lam0 ∧ 0 ≤ Λ' ∧
      Ch01Huska.CoeffBdOn (Ω ×ˢ Ioo 0 1) lam0 Λ' a b (fun X => c X - m X.2) := by
  obtain ⟨hac, hbc, -, ⟨Λ, hΛ0, hΛ⟩, ⟨lam0, hlam0, hell⟩⟩ := Ch02Eig.coeff_facts hset hper
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    hm.continuousOn
  have hΩo : IsOpen Ω := hset.1.1.isOpen
  have hS : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ univ :=
    prod_mono subset_closure (subset_univ _)
  have hSm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  refine ⟨lam0, Λ + |B|, hlam0, add_nonneg hΛ0 (abs_nonneg _), ⟨fun X hX ξ => hell X.1 hX.1 X.2 ξ,
    fun X hX => ?_, fun i j => ?_, fun i => ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := hΛ X.1 (subset_closure hX.1) X.2
    have hmX : |m X.2| ≤ |B| := by
      have := hB X.2 (Ioo_subset_Icc_self hX.2)
      rw [Real.norm_eq_abs] at this
      exact this.trans (le_abs_self _)
    refine ⟨fun i j => (h1 i j).trans (le_add_of_nonneg_right (abs_nonneg _)),
      h2.trans (le_add_of_nonneg_right (abs_nonneg _)), ?_⟩
    exact (abs_sub _ _).trans (add_le_add h3 hmX)
  · exact ((Ch02Eig.continuousOn_entry hac i j).mono hS).aestronglyMeasurable hSm
  · exact (((EuclideanSpace.proj i).continuous.comp_continuousOn hbc).mono hS).aestronglyMeasurable
      hSm

/-- A continuous function on `Ω̄ × [0, 1]`, equal at `t = 0` and `t = 1` on `Ω`, is so on `Ω̄`. -/
theorem eq_one_closure {Ω : Set E} {φ : E × ℝ → ℝ} (hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1))
    (hper : ∀ x ∈ Ω, φ (x, 0) = φ (x, 1)) : ∀ x ∈ closure Ω, φ (x, 0) = φ (x, 1) := by
  have h0 : ContinuousOn (fun x => φ (x, 0)) (closure Ω) :=
    hφc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, zero_le_one⟩
  have h1 : ContinuousOn (fun x => φ (x, 1)) (closure Ω) :=
    hφc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, zero_le_one, le_rfl⟩
  exact EqOn.of_subset_closure (fun x hx => hper x hx) h0 h1 subset_closure subset_rfl

/-! ### The two comparisons (`N ≥ 1`) -/

/-- **Upper comparison**: `m ≥ c` on `Ω̄ × [0, 1]` (`m` smooth) gives `−λ₁ ≤ ∫_0^1 m`. -/
theorem upper_core (hN : 0 < N) {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    {lam : ℝ} {φ : E × ℝ → ℝ}
    (hφ : IsPeriodicParabolicStrongSolution Ω 1 a b c p 0 φ (fun X => lam * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < φ X) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (hmc : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1, c (x, t) ≤ m t) :
    -lam ≤ ∫ t in (0 : ℝ)..1, m t := by
  have hΩs := (isSmoothConnectedDomain_iff.mp hset.1.1).1
  have hK : IsCompact (closure Ω) := Ch02Eig.setting_isCompact_closure hset
  have hne : (closure Ω).Nonempty :=
    ((isSmoothConnectedDomain_iff.mp hset.1.1).2.nonempty).mono subset_closure
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := hφ.2.1.1
  have hper1 := eq_one_closure hφc hφ.2.2.2
  have hv := srcSol_mul hφ hm
  obtain ⟨Dv, hDc, hDd, hBc⟩ := hv.grad
  obtain ⟨lam0, Λ', hlam0, -, hco⟩ := coeffBdOn_sub hset hper hm.continuous
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne
    (hφc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, zero_le_one⟩ : ContinuousOn (fun x => φ (x, 0)) (closure Ω))
  have hM0 : 0 < φ (x₀, 0) := hφpos _ ⟨hx₀, le_rfl, zero_le_one⟩
  have h := Ch02Evol.wmp_source hN hΩs hlam0 hco (k := 0) le_rfl
    (fun X hX => by linarith [hmc X.1 (subset_closure hX.1) X.2 (Ioo_subset_Icc_self hX.2)])
    hv.cont (fun Q' h1 h2 h3 => strongSub_of_strongSol (hv.strong Q' h1 h2 h3)) le_rfl
    (Eventually.of_forall fun X => le_rfl) hDc hDd (fun X hX => (hBc X hX).le)
    (fun X hX => ⟨hset.2.1 X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩, le_rfl⟩) hM0.le
    (fun x hx => by simpa using hmax hx) x₀ hx₀ 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_mul, Real.exp_zero, one_mul, add_zero, ← hper1 x₀ hx₀] at h
  have he : Real.exp (-lam * 1 - ∫ s in (0 : ℝ)..1, m s) ≤ 1 := by
    by_contra hlt
    push Not at hlt
    nlinarith
  rw [Real.exp_le_one_iff] at he
  linarith

/-- **Lower comparison**: `m ≤ c` on `Ω̄ × [0, 1]` (`m` smooth) gives `λ₁ ≤ −∫_0^1 m`. -/
theorem lower_core (hN : 0 < N) {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    {lam : ℝ} {φ : E × ℝ → ℝ}
    (hφ : IsPeriodicParabolicStrongSolution Ω 1 a b c p 0 φ (fun X => lam * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < φ X) {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    (hmc : ∀ x ∈ closure Ω, ∀ t ∈ Icc (0 : ℝ) 1, m t ≤ c (x, t)) :
    lam ≤ -∫ t in (0 : ℝ)..1, m t := by
  have hΩs := (isSmoothConnectedDomain_iff.mp hset.1.1).1
  have hΩo : IsOpen Ω := hset.1.1.isOpen
  have hK : IsCompact (closure Ω) := Ch02Eig.setting_isCompact_closure hset
  have hne : (closure Ω).Nonempty :=
    ((isSmoothConnectedDomain_iff.mp hset.1.1).2.nonempty).mono subset_closure
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := hφ.2.1.1
  have hper1 := eq_one_closure hφc hφ.2.2.2
  obtain ⟨x₁, hx₁, hmin⟩ := hK.exists_isMinOn hne
    (hφc.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, zero_le_one⟩ : ContinuousOn (fun x => φ (x, 0)) (closure Ω))
  set m₀ := φ (x₁, 0) with hm₀
  have hm0 : 0 < m₀ := hφpos _ ⟨hx₁, le_rfl, zero_le_one⟩
  have hv := srcSol_mul hφ hm
  have hw := (srcSol_const (Ω := Ω) (a := a) (b := b) (p := p) (s := 0) (t := 1)
    (c := fun X => c X - m X.2) m₀).sub hv
  obtain ⟨Dw, hDc, hDd, hBc⟩ := hw.grad
  obtain ⟨lam0, Λ', hlam0, hΛ', hco⟩ := coeffBdOn_sub hset hper hm.continuous
  have hSm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have h := Ch02Evol.wmp_source hN hΩs hlam0 hco (k := Λ') hΛ'
    (fun X hX => (le_abs_self _).trans (hco.hbd X hX).2.2)
    hw.cont (fun Q' h1 h2 h3 => strongSub_of_strongSol (hw.strong Q' h1 h2 h3)) (F := 0) le_rfl
    (by
      filter_upwards [ae_restrict_mem hSm] with X hX
      have := hmc X.1 (subset_closure hX.1) X.2 (Ioo_subset_Icc_self hX.2)
      simp only [sub_zero]
      nlinarith)
    hDc hDd (fun X hX => (hBc X hX).le)
    (fun X hX => ⟨hset.2.1 X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩, le_rfl⟩) le_rfl
    (fun x hx => by
      have : m₀ ≤ φ (x, 0) := hmin hx
      simp only [mul_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, sub_zero]
      linarith) x₁ hx₁ 1 ⟨zero_le_one, le_rfl⟩
  simp only [zero_mul, add_zero, mul_zero, ← hper1 x₁ hx₁] at h
  have he : 1 ≤ Real.exp (-lam * 1 - ∫ s in (0 : ℝ)..1, m s) := by
    by_contra hlt
    push Not at hlt
    nlinarith
  rw [Real.one_le_exp_iff] at he
  linarith

/-! ### `N = 0` -/

/-- **Remark 2.2.2 for `N = 0`**: the eigenvalue is `−∫_0^1 c(0, t) dt`. -/
theorem rem_2_2_2_dim_zero (hN : N = 0) {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    {lam1 : ℝ} (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1 a b c p 0 lam1) :
    -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 ∧
      lam1 ≤ -(∫ t in (0 : ℝ)..1, sInf ((fun x => c (x, t)) '' Ω)) := by
  subst hN
  have hΩs := hset.1.1
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩs).1.isBounded
  obtain ⟨x₀, hx₀⟩ : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hΩs).2.nonempty
  have hΩu : Ω = univ := eq_univ_of_forall fun z => Subsingleton.elim x₀ z ▸ hx₀
  subst hΩu
  have hcc : ContinuousOn c ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ univ) :=
    Ch02Eig.continuousOn_univ_of_periodic isClosed_univ one_pos (by
      have := hset.1.2.2.2.2.1; rwa [closure_univ] at this)
      fun x _ t => (hper x (by simp) t).2.2
  set C : ℝ → ℝ := fun t => c (0, t) with hC
  have hCc : Continuous C := continuousOn_univ.1 <|
    hcc.comp (continuous_const.prodMk continuous_id).continuousOn fun t _ =>
      ⟨mem_univ _, mem_univ _⟩
  have hcC : ∀ X : EuclideanSpace ℝ (Fin 0) × ℝ, c X = C X.2 := fun X => by
    simp only [hC]
    congr 1
    exact Prod.ext (Subsingleton.elim _ _) rfl
  set I : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, C s with hI
  have hId : ∀ t, HasDerivAt I (C t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hCc.intervalIntegrable _ _)
      (hCc.stronglyMeasurableAtFilter _ _) hCc.continuousAt
  have hI0 : I 0 = 0 := by simp [hI]
  set lam : ℝ := -I 1 with hlam
  set g : ℝ → ℝ := fun t => Real.exp (I t + lam * t) with hg
  have hgd : ∀ t, HasDerivAt g ((C t + lam) * g t) t := fun t => by
    have h2 : HasDerivAt (fun t => lam * t) lam t := by
      simpa using (hasDerivAt_id t).const_mul lam
    have h1 := (hId t).add h2
    exact h1.exp.congr_deriv (by simp only [hg, Pi.add_apply]; ring)
  have hg'c : Continuous fun t => (C t + lam) * g t := by
    simp only [hg]
    have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (hId t).continuousAt
    fun_prop
  set φ1 : EuclideanSpace ℝ (Fin 0) × ℝ → ℝ := fun X => g X.2 with hφ1d
  have hφ0 : ∀ x, φ1 (x, 0) = 1 := fun x => by simp [hφ1d, hg, hI0]
  have hφT : ∀ x, φ1 (x, 1) = 1 := fun x => by
    simp only [hφ1d, hg, hlam, mul_one, add_neg_cancel, Real.exp_zero]
  have hvol : volume ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioc (0 : ℝ) 1) ≠ ⊤ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    exact ENNReal.mul_ne_top hΩb.measure_lt_top.ne (by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hIc : Continuous I := continuous_iff_continuousAt.2 fun t => (hId t).continuousAt
  have hφc : ContinuousOn φ1 ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Icc 0 1) := by
    simp only [hφ1d, hg]; fun_prop
  have hφ1 : IsPeriodicParabolicStrongSolution univ 1 a b c p 0 φ1
      (fun X => lam * φ1 X) :=
    ⟨fun q _ => Ch02Eig.strongSol_dim_zero (MeasurableSet.univ.prod measurableSet_Ioc) hvol
      (fun X hX => ⟨mem_univ _, Ioc_subset_Icc_self hX.2⟩) hgd hg'c
      (fun X _ => by rw [hcC]; simp only [hφ1d]; ring),
      (Ch02Eig.bc_dim_zero hφc).1, (Ch02Eig.bc_dim_zero hφc).2, fun x _ => by rw [hφ0, hφT]⟩
  obtain ⟨-, -, -, -, -, -, h4⟩ := hlam1
  have heq : lam = lam1 := h4 lam φ1 hφ1 (fun X _ => (Real.exp_pos _).le)
    ⟨(0, 1), ⟨mem_univ _, one_pos, le_rfl⟩, (Real.exp_pos _).ne'⟩
  have himg : ∀ t, (fun x => c (x, t)) '' (univ : Set (EuclideanSpace ℝ (Fin 0))) = {C t} :=
    fun t => by
      rw [show (fun x => c (x, t)) = fun _ => C t from funext fun x => hcC (x, t)]
      exact univ_nonempty.image_const (C t)
  simp only [himg, csSup_singleton, csInf_singleton]
  rw [← heq]
  exact ⟨le_rfl, le_rfl⟩

/-! ### The theorem -/

/-- **Lam–Lou, Remark 2.2.2** (internal form of `lamlou_rem_2_2_2`). -/
theorem rem_2_2_2 {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E}
    {c : E × ℝ → ℝ} (hset : IsParabolicObliqueSetting Ω 1 a b c p 0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + 1) = a (x, t) ∧ b (x, t + 1) = b (x, t) ∧ c (x, t + 1) = c (x, t))
    {lam1 : ℝ} (hlam1 : IsPeriodicParabolicPrincipalEigenvalue Ω 1 a b c p 0 lam1) :
    -(∫ t in (0 : ℝ)..1, sSup ((fun x => c (x, t)) '' Ω)) ≤ lam1 ∧
      lam1 ≤ -(∫ t in (0 : ℝ)..1, sInf ((fun x => c (x, t)) '' Ω)) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · exact rem_2_2_2_dim_zero hN hset hper hlam1
  have hK : IsCompact (closure Ω) := Ch02Eig.setting_isCompact_closure hset
  have hne : Ω.Nonempty := (isSmoothConnectedDomain_iff.mp hset.1.1).2.nonempty
  obtain ⟨-, -, hcc, -, -⟩ := Ch02Eig.coeff_facts hset hper
  obtain ⟨φ, hφ, hφpos, -⟩ := hlam1
  set M : ℝ → ℝ := fun t => sSup ((fun x => c (x, t)) '' Ω) with hM
  set M' : ℝ → ℝ := fun t => sSup ((fun x => -c (x, t)) '' Ω) with hM'
  have hMc : Continuous M := continuous_sSup_slice hK hne hcc
  have hM'c : Continuous M' := continuous_sSup_slice hK hne (c := fun X => -c X) hcc.neg
  have hsl : ∀ t, ContinuousOn (fun x => c (x, t)) (closure Ω) := fun t =>
    hcc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, mem_univ _⟩
  have hcM : ∀ x ∈ closure Ω, ∀ t, c (x, t) ≤ M t := fun x hx t =>
    le_sSup_image_of_mem_closure hK (hsl t) hx
  have hcM' : ∀ x ∈ closure Ω, ∀ t, -M' t ≤ c (x, t) := fun x hx t => by
    have := le_sSup_image_of_mem_closure hK (f := fun x => -c (x, t)) (hsl t).neg hx
    simp only [hM'] at this ⊢
    linarith
  have hinf : ∀ t, sInf ((fun x => c (x, t)) '' Ω) = -M' t := fun t =>
    sInf_image_eq_neg Ω (fun x => c (x, t))
  constructor
  · -- `−∫ max c ≤ λ₁`
    suffices h : -lam1 ≤ ∫ t in (0 : ℝ)..1, M t by simp only [hM] at h; linarith
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 M hMc.continuousOn (ε / 2)
      (by positivity)
    have hm : ContDiff ℝ ∞ (fun t => q.eval t + ε / 2) :=
      (Polynomial.contDiff_aeval q ∞).add contDiff_const
    have h1 := upper_core hN hset hper hφ hφpos hm fun x hx t ht => by
      have := hcM x hx t
      have := (abs_lt.1 (hq t ht)).1
      linarith
    have hqc : Continuous fun t => q.eval t + ε / 2 := hm.continuous
    have h2 : ∫ t in (0 : ℝ)..1, (q.eval t + ε / 2) ≤ ∫ t in (0 : ℝ)..1, (M t + ε) :=
      intervalIntegral.integral_mono_on zero_le_one (hqc.intervalIntegrable 0 1)
        ((hMc.add continuous_const).intervalIntegrable 0 1) fun t ht => by
          have := (abs_lt.1 (hq t ht)).2
          linarith
    rw [intervalIntegral.integral_add (hMc.intervalIntegrable 0 1) intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] at h2
    linarith
  · -- `λ₁ ≤ −∫ min c`
    simp only [hinf, intervalIntegral.integral_neg, neg_neg]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn 0 1 (fun t => -M' t)
      hM'c.neg.continuousOn (ε / 2) (by positivity)
    have hm : ContDiff ℝ ∞ (fun t => q.eval t - ε / 2) :=
      (Polynomial.contDiff_aeval q ∞).sub contDiff_const
    have h1 := lower_core hN hset hper hφ hφpos hm fun x hx t ht => by
      have := hcM' x hx t
      have := (abs_lt.1 (hq t ht)).2
      linarith
    have hqc : Continuous fun t => q.eval t - ε / 2 := hm.continuous
    have h2 : ∫ t in (0 : ℝ)..1, (-M' t - ε) ≤ ∫ t in (0 : ℝ)..1, (q.eval t - ε / 2) :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hM'c.neg.sub continuous_const).intervalIntegrable 0 1)
        (hqc.intervalIntegrable 0 1) fun t ht => by
          have := (abs_lt.1 (hq t ht)).1
          linarith
    have e := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := 1)
      (f := fun t => -M' t) (g := fun _ => ε) (hM'c.neg.intervalIntegrable 0 1)
      intervalIntegrable_const
    simp only [intervalIntegral.integral_neg, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero, one_mul] at e
    linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Qual

end
