/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.LogUpper
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicStrongSolution
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.StrongLift
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongAux
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222

/-!
# The periodic logistic equation: a positive periodic state (internal)

Lam–Lou §2.3, (2.36) divided by `τ`, on the axis `x_1 = 0` of the competition system, second
part. Let `φ > 0` be a periodic strong eigenfunction of
`φ_t − d_0 Δφ − σ_0 m φ = μ φ` (Neumann, period `1`) with `μ < 0` (instability of `0`).

* `isSrcSol_of_periodicStrong`: a periodic strong solution of `φ_t − aD²φ − bDφ − cφ = f` is in
  the source class on `[0, 1]` with zero-order coefficient `0` and source `f + cφ`;
* `isSrcSol_congr_bdry`: only the boundary values of `p, p⁰` matter;
* `sol_snd_eq_zero`: a solution with `u_1(·, 0) = 0` has `u_1 ≡ 0`;
* `exists_lower`: `εφ` is a subsolution of the logistic equation when `σ_0 εφ ≤ −μ`; hence
  `pmap (εφ(·, 0), 0) ≥ (εφ(·, 0), 0)` in the first component (the data are liftable,
  `mem_liftSet_of_strong`);
* `exists_pos_fix`: there is a fixed point `(θ, 0) ∈ D` of the period map with `θ ≥ εφ(·, 0) > 0`
  (the maximal state of `exists_upper_fix` lies above the nondecreasing orbit of `εφ(·, 0)`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.isSrcSol_of_periodicStrong`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_lower`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys2.NeuSys.exists_pos_fix`
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open ReactionDiffusionLib.LamLou.Internal.Ch02Param ReactionDiffusionLib.LamLou.Internal.Ch02Eig
open ReactionDiffusionLib.LamLou.Internal.Ch02Sys

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {d : Fin 2 → ℝ} {hN : 0 < N}

/-- The zero-order term moved into the source. -/
theorem strongSol_zero_c {q : ℝ} {Q : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (h : LamLou.IsParabolicStrongSolution q Q a b c f u) :
    LamLou.IsParabolicStrongSolution q Q a b (fun _ => 0) (fun X => f X + c X * u X) u := by
  obtain ⟨ut, ux, uxx, hW, heq⟩ := h
  refine ⟨ut, ux, uxx, hW, heq.mono fun X hX => ?_⟩
  simp only [zero_mul, sub_zero]
  linarith

/-- **Periodic strong solutions are source-class solutions on `[0, 1]`.** -/
theorem isSrcSol_of_periodicStrong {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 φ f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 a b c p p0 φ f) :
    IsSrcSol Ω a b p (fun _ => 0) p0 0 1 (fun X => f X + c X * φ X) φ := by
  obtain ⟨hs, hsub, hsup, -⟩ := hφ
  obtain ⟨D, hDc, hDd, hB⟩ := exists_bc_eq_zero hsub hsup Ioc_subset_Icc_self
  refine ⟨hsub.1, fun Q' hQ'o hQ'c hQ'sub => ?_,
    ⟨D, hDc.mono (prod_mono subset_rfl Ioc_subset_Icc_self),
      fun X hX => hDd X ⟨hX.1, Ioc_subset_Icc_self hX.2⟩, hB⟩⟩
  have hQ'Q : Q' ⊆ Ω ×ˢ Ioc 0 1 := fun X hX => by
    have := hQ'sub (subset_closure hX)
    exact ⟨this.1, this.2.1, this.2.2.le⟩
  have hfin : volume Q' ≠ ⊤ :=
    (hQ'c.measure_lt_top.trans_le' (measure_mono subset_closure)).ne
  have hq : (1 : ℝ) < (N : ℝ) + 2 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  have hr : (N : ℝ) + 1 ≤ (N : ℝ) + 2 := by linarith
  exact strongSol_zero_c (strongSol_restrict hQ'Q hfin hr (hs _ hq))

/-- **Only the boundary values of `p, p⁰` matter.** -/
theorem isSrcSol_congr_bdry {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p p' : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 p0' F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}
    (hu : IsSrcSol Ω a b p c p0 s t F u)
    (hpp : ∀ X ∈ frontier Ω ×ˢ Ioc s t, p X = p' X ∧ p0 X = p0' X) :
    IsSrcSol Ω a b p' c p0' s t F u := by
  obtain ⟨Du, hDc, hDd, hB⟩ := hu.grad
  refine ⟨hu.cont, hu.strong, ⟨Du, hDc, hDd, fun X hX => ?_⟩⟩
  rw [← (hpp X hX).1, ← (hpp X hX).2]
  exact hB X hX

namespace NeuSys

variable (P : NeuSys hN Ω d) {σ : Fin 2 → ℝ} {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **The second species vanishes identically if its data vanish.** -/
theorem sol_snd_eq_zero {T : ℝ}
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : P.Sol σ m 0 T u) {R : ℝ}
    (hmR : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ R)
    (hb : ∀ i, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u i X ∧ u i X ≤ R)
    (h0 : ∀ y ∈ closure Ω, u 1 (y, 0) = 0) :
    ∀ y ∈ closure Ω, ∀ t ∈ Icc 0 T, u 1 (y, t) = 0 := by
  have o := bound_open hmR hb
  have hle := IsSrcSol.le_of_lin (P.hyp 1) (hu 1) (κ := fun X => σ 1 * (m X - u 0 X - u 1 X))
    (M := |σ 1| * (3 * R)) (r := 0) (fun X hX => ?_) (fun X _ => ?_) le_rfl
    (fun z hz => (h0 z hz).le)
  · intro y hy t ht
    exact le_antisymm (hle y hy t ht) (hb 1 _ ⟨hy, ht⟩).1
  · obtain ⟨h1, h2, -⟩ := o X hX
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h2 0
    have := h2 1
    rw [abs_le] at *
    constructor <;> linarith
  · simp only [compSrc]
    nlinarith

/-- **The eigenfunction gives a subsolution of the logistic equation.** See the module
docstring. -/
theorem exists_lower (hc : CompCoef Ω σ m) {μ : ℝ} {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 0)) 0 (fun X => σ 0 * m X)
      (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun X => μ * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < φ X) :
    ∃ φ₀ : C(closure Ω, ℝ), (∀ y, φ₀ y = φ (y, 0)) ∧ φ₀ ∈ P.L 0 ∧ ∀ ε : ℝ, 0 < ε →
      (∀ X ∈ closure Ω ×ˢ Icc 0 1, σ 0 * (ε * φ X) ≤ -μ) →
      (![ε • φ₀, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
        ∀ y, ε * φ₀ y ≤ P.pmap σ m ![ε • φ₀, 0] 0 y := by
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := hφ.2.1.1
  have hper := Ch02Qual.eq_one_closure hφc hφ.2.2.2
  set φ₀ : C(closure Ω, ℝ) := ⟨fun y => φ ((y : EuclideanSpace ℝ (Fin N)), 0),
    hφc.comp_continuous (continuous_subtype_val.prodMk continuous_const)
      fun y => ⟨y.2, le_rfl, zero_le_one⟩⟩ with hφ₀
  have hL : φ₀ ∈ P.L 0 := mem_liftSet_of_strong (P.set 0 one_pos)
    (fun X hX => ⟨(P.heq 0 X ⟨hX.1, mem_univ _⟩).1, (P.heq 0 X ⟨hX.1, mem_univ _⟩).2⟩) hφ
    (fun y => rfl)
  refine ⟨φ₀, fun y => rfl, hL, fun ε hε hsm => ?_⟩
  set x : Fin 2 → C(closure Ω, ℝ) := ![ε • φ₀, 0] with hx
  have hxD : x ∈ P.D := by
    refine P.mem_D.2 fun i => ?_
    fin_cases i
    · refine ⟨(P.L 0).smul_mem ε hL, fun y => ?_⟩
      have := hφpos ((y : EuclideanSpace ℝ (Fin N)), 0) ⟨y.2, le_rfl, zero_le_one⟩
      change 0 ≤ ε * φ ((y : EuclideanSpace ℝ (Fin N)), 0)
      exact mul_nonneg hε.le this.le
    · exact ⟨by simp [hx], fun _ => by simp [hx]⟩
  refine ⟨hxD, fun y => ?_⟩
  -- the solution and the bounds
  obtain ⟨R, hR0, hmR, hxR⟩ := P.exists_bound hc x
  obtain ⟨u, hu, hu0, hb⟩ := P.exists_sol' hc le_rfl hR0 hmR hxD
    (fun i y => (le_abs_self _).trans (hxR i y))
  have hu1 := P.sol_snd_eq_zero hu hmR hb (fun z hz => by rw [hu0 1 ⟨z, hz⟩]; simp [hx])
  obtain ⟨Cφ, hCφ⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn
    (hφc.const_smul ε)
  -- the subsolution in the source class
  have hw := isSrcSol_congr_bdry ((isSrcSol_of_periodicStrong hφ).smul ε)
    (p' := ptOf (P.β 0)) (p0' := p0Of (P.γ 0)) fun X hX =>
      ⟨(P.heq 0 X ⟨hX.1, mem_univ _⟩).1.symm, (P.heq 0 X ⟨hX.1, mem_univ _⟩).2.symm⟩
  have hv := (hu 0).sub hw
  have o := bound_open hmR hb
  have hge := IsSrcSol.ge_of_lin (P.hyp 0) hv
    (κ := fun X => σ 0 * (m X - u 0 X - ε * φ X)) (M := |σ 0| * (R + R + Cφ)) (r := 0)
    (fun X hX => ?_) (fun X hX => ?_) le_rfl (fun z hz => ?_)
  · have h1 := hge y y.2 1 ⟨zero_le_one, le_rfl⟩
    rw [P.pmap_eq hc hxD le_rfl hu hu0 hb 0 y]
    have e : φ₀ y = φ ((y : EuclideanSpace ℝ (Fin N)), 1) := hper y y.2
    rw [e]
    linarith
  · obtain ⟨h1, h2, -⟩ := o X hX
    have hX' : X ∈ closure Ω ×ˢ Icc 0 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have h3 := hCφ X hX'
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs] at h3
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have := h2 0
    rw [abs_le] at *
    constructor <;> linarith
  · have hX' : X ∈ closure Ω ×ˢ Icc 0 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have e1 : u 1 X = 0 := hu1 X.1 hX'.1 X.2 hX'.2
    have hφX := hφpos X hX'
    have hsX := hsm X hX'
    have hw0 : 0 ≤ ε * φ X := by positivity
    have hprod : 0 ≤ ε * φ X * (-μ - σ 0 * (ε * φ X)) := mul_nonneg hw0 (by linarith)
    simp only [compSrc, e1]
    nlinarith
  · rw [hu0 0 ⟨z, hz⟩]
    simp [hx, hφ₀]

variable [CompactSpace (closure Ω)]

/-- **A positive periodic state of the logistic equation** (instability of `0`, `μ < 0`). -/
theorem exists_pos_fix (hc : CompCoef Ω σ m) {μ : ℝ} (hμ : μ < 0)
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω 1 (constA N (d 0)) 0 (fun X => σ 0 * m X)
      (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun X => μ * φ X))
    (hφpos : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 < φ X) :
    ∃ θ : C(closure Ω, ℝ), (![θ, 0] : Fin 2 → C(closure Ω, ℝ)) ∈ P.D ∧
      P.pmap σ m ![θ, 0] = ![θ, 0] ∧ ∃ ε : ℝ, 0 < ε ∧ ∀ y : closure Ω,
        ε * φ ((y : EuclideanSpace ℝ (Fin N)), 0) ≤ θ y := by
  obtain ⟨φ₀, hφ₀, -, hlow⟩ := P.exists_lower hc hφ hφpos
  obtain ⟨R, hR0, hmR, -⟩ := P.exists_bound hc (fun _ => 0)
  have hφc : ContinuousOn φ (closure Ω ×ˢ Icc 0 1) := hφ.2.1.1
  obtain ⟨Cφ, hCφ⟩ := (P.isCompact_closure.prod isCompact_Icc).exists_bound_of_continuousOn hφc
  set C := max Cφ 1 with hC
  have hC1 : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hφC : ∀ X ∈ closure Ω ×ˢ Icc 0 1, φ X ≤ C := fun X hX => by
    have := hCφ X hX
    rw [Real.norm_eq_abs] at this
    exact ((le_abs_self _).trans this).trans (le_max_left _ _)
  -- the size of `ε`
  set M := R + 1 with hM
  have hMpos : 0 < M := by linarith
  set ε := min (M / C) ((-μ) / ((|σ 0| + 1) * C)) with hε
  have hden : 0 < (|σ 0| + 1) * C := by positivity
  have hεpos : 0 < ε := lt_min (div_pos hMpos hC1) (div_pos (by linarith) hden)
  have hεC : ε * C ≤ M := by
    have := min_le_left (M / C) ((-μ) / ((|σ 0| + 1) * C))
    rw [← hε, le_div_iff₀ hC1] at this
    exact this
  have hεC' : ε * ((|σ 0| + 1) * C) ≤ -μ := by
    have := min_le_right (M / C) ((-μ) / ((|σ 0| + 1) * C))
    rw [← hε, le_div_iff₀ hden] at this
    exact this
  have hsm : ∀ X ∈ closure Ω ×ˢ Icc 0 1, σ 0 * (ε * φ X) ≤ -μ := fun X hX => by
    have h1 := hφC X hX
    have h2 := (hφpos X hX).le
    have hσ0 : σ 0 = |σ 0| := (abs_of_nonneg (hc.hσ 0)).symm
    have h3 : σ 0 * (ε * φ X) ≤ |σ 0| * (ε * C) := by
      rw [← hσ0]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hεpos.le) (hc.hσ 0)
    have h4 : 0 ≤ ε * C := by positivity
    nlinarith
  obtain ⟨hxD, hxle⟩ := hlow ε hεpos hsm
  set xε : Fin 2 → C(closure Ω, ℝ) := ![ε • φ₀, 0] with hxε
  have hxε1 : xε 1 = 0 := by simp [hxε]
  have hxε0 : ∀ y, xε 0 y = ε * φ₀ y := fun y => by simp [hxε]
  -- the lower orbit is above `εφ₀`
  have hlo : ∀ n y, ε * φ₀ y ≤ (P.pmap σ m)^[n] xε 0 y := by
    intro n
    induction n with
    | zero => exact fun y => (hxε0 y).ge
    | succ n ih =>
      intro y
      rw [Function.iterate_succ_apply']
      have hc' := (P.pmap_compete hc (P.iter_mem hc hxD n) hxD (fun z => (hxε0 z).trans_le (ih z))
        (fun z => by rw [P.iter_snd hc hxD hxε1 n, hxε1])) y
      exact (hxle y).trans hc'.1
  -- the maximal state
  have hmM : ∀ X ∈ closure Ω ×ˢ (univ : Set ℝ), |m X| ≤ M := fun X hX =>
    (hmR X hX).trans (by linarith)
  obtain ⟨θ, hθD, hθfix, -, hlim, -⟩ := P.exists_upper_fix hc hMpos.le hmM
  set xM : Fin 2 → C(closure Ω, ℝ) := ![ContinuousMap.const (closure Ω) M, 0] with hxM
  have hxMD : xM ∈ P.D := P.const_axis_mem_D hMpos.le
  have hdom := P.iter_le_of_le hc hxMD hxD (by simp [hxM]) (fun z => by
    rw [hxε0 z, hφ₀ z]
    have h1 := hφC ((z : EuclideanSpace ℝ (Fin N)), 0) ⟨z.2, le_rfl, zero_le_one⟩
    have : ε * φ ((z : EuclideanSpace ℝ (Fin N)), 0) ≤ ε * C :=
      mul_le_mul_of_nonneg_left h1 hεpos.le
    simp only [hxM, Matrix.cons_val_zero, ContinuousMap.const_apply]
    linarith)
  refine ⟨θ, hθD, hθfix, ε, hεpos, fun y => ?_⟩
  have ht : Tendsto (fun n => (P.pmap σ m)^[n] xM 0 y) atTop (𝓝 (θ y)) := by
    have := ((continuous_eval_const y).tendsto _).comp
      (((continuous_apply 0).tendsto _).comp hlim)
    simpa [Function.comp_def] using this
  rw [← hφ₀ y]
  exact ge_of_tendsto' ht fun n => (hlo n y).trans (hdom n y)

end NeuSys

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys2

end
