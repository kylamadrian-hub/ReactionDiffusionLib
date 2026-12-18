/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.KreinRutman.Basic

import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Convex.SchauderFixedPoint
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.Analysis.Normed.Operator.Compact.Adjoint

/-!
# The Krein–Rutman Theorem (Weak Total-Cone and Amann Strongly Positive Versions)

Building on `PaperLib.Analysis.Normed.KreinRutman.Basic`, this module proves:

1. **Krein–Rutman theorem (weak / total-cone version)**: a compact cone-preserving operator `T`
   on a real Banach space with a total cone `K` and strictly positive Gelfand spectral radius
   `r = gelfandRadius T > 0` admits both a nonzero eigenvector `u ∈ K` with `T u = r • u` and a
   nonzero dual eigenvector `φ ∈ dualCone K` with `precomp ℝ T φ = r • φ`.
2. **Amann's strongly positive Krein–Rutman theorem**: a compact strongly positive operator `T` on
   a nontrivial real Banach space with a solid cone `K` satisfies `r = gelfandRadius T > 0`, has an
   interior eigenvector `u ∈ interior K`, a strictly positive dual eigenvector `φ ∈ dualCone K`,
   algebraic simplicity of `r` (`finrank = 1` for both `eigenspace` and `maxGenEigenspace`, with
   `genEigenspace T r 2 = eigenspace T r`), and uniqueness of positive eigenvectors up to positive
   scalars.
3. **Concrete `[Nontrivial]` positive and sharpness witnesses** on `Fin 2 → ℝ`.

## Main declarations

* Weak (total-cone) Krein–Rutman theorem:
  - `ContinuousLinearMap.exists_mem_cone_eigenvector_gelfandRadius`
  - `ContinuousLinearMap.exists_mem_dualCone_eigenvector_gelfandRadius`
  - `ContinuousLinearMap.kreinRutman_totalCone`
* Amann's strongly positive Krein–Rutman theorem:
  - `ContinuousLinearMap.gelfandRadius_pos_of_isStronglyPositiveOp`
  - `ContinuousLinearMap.kreinRutman_stronglyPositive`
* Concrete positive and sharpness witnesses:
  - `nonnegCone_finTwo_isSolidCone`
  - `ContinuousLinearMap.stronglyPositiveFinTwo_witness`
  - `ContinuousLinearMap.nilpotentFinTwo_not_stronglyPositive_witness`
  - `ContinuousLinearMap.rotationFinTwo_not_mapsTo_nonnegCone_witness`
-/

@[expose] public section

open Filter Metric Set Topology
open scoped ENNReal NNReal

/-! ### Part 3: Krein–Rutman theorem (weak / total-cone version) -/

namespace ContinuousLinearMap

section KreinRutmanTotalCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Helper: given a compact operator `T` on a real Banach space with `r = gelfandRadius T > 0`
and a total cone `K`, there exist `u ∈ K` and `c > 0` with `c * r ^ k ≤ ‖(T ^ k) u‖` for all `k`. -/
private lemma exists_cone_lower_growth_of_gelfandRadius_pos {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hr : 0 < gelfandRadius T) :
    ∃ u ∈ K, ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, c * (gelfandRadius T) ^ k ≤ ‖(T ^ k) u‖ := by
  have hE_nontriv : Nontrivial E := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hT0 : T = 0 := Subsingleton.elim T 0
    rw [hT0, gelfandRadius_zero] at hr
    exact lt_irrefl 0 hr
  have hEnd_nontriv : Nontrivial
      (TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E) := by
    obtain ⟨x, hx⟩ := exists_ne (0 : E)
    refine ⟨1, 0, fun h10 ↦ hx ?_⟩
    have h0 := congrArg (fun L : TauCeti.Complexification E →L[ℂ] _ ↦
      (L (TauCeti.Complexification.ofReal x)).re) h10
    simpa using h0
  obtain ⟨μ, hμ_spec, hμ_nnnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius T.complexify
  rw [spectralRadius_complexify_eq_gelfandRadius] at hμ_nnnorm
  have hμ_norm : ‖μ‖ = gelfandRadius T := by
    have h := congrArg ENNReal.toReal hμ_nnnorm
    simpa [ENNReal.toReal_ofReal hr.le] using h
  have hμ_ne : μ ≠ 0 := norm_pos_iff.mp (hμ_norm.symm ▸ hr)
  let A : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E :=
    T.complexify - μ • (1 : TauCeti.Complexification E →L[ℂ] TauCeti.Complexification E)
  have hA_closed :
      IsClosed (LinearMap.range A.toLinearMap : Set (TauCeti.Complexification E)) :=
    isClosed_range_sub_smul_of_isCompact hT.complexify hμ_ne
  have hA_not_surj : ¬ Function.Surjective A := fun hsurj ↦
    notMem_spectrum_of_surjective_sub_smul hT.complexify hμ_ne hsurj hμ_spec
  obtain ⟨z₀, hz₀⟩ : ∃ z₀, z₀ ∉ LinearMap.range A.toLinearMap := by
    by_contra h
    push Not at h
    exact hA_not_surj h
  have hz₀_cl : z₀ ∉ (LinearMap.range A.toLinearMap).topologicalClosure := by
    rwa [hA_closed.submodule_topologicalClosure_eq]
  rw [Submodule.mem_topologicalClosure_iff_forall_dual_eq_zero] at hz₀_cl
  push Not at hz₀_cl
  obtain ⟨ψ, hψ_ker, hψ_z₀⟩ := hz₀_cl
  have hψ_eig : ∀ z, ψ (T.complexify z) = μ * ψ z := fun z ↦ by
    have h0 : ψ (A z) = 0 := hψ_ker (A z) ⟨z, rfl⟩
    change ψ (T.complexify z - μ • z) = 0 at h0
    rw [map_sub, map_smul, smul_eq_mul, sub_eq_zero] at h0
    exact h0
  have hψ_pow : ∀ (k : ℕ) (z : TauCeti.Complexification E),
      ψ ((T.complexify ^ k) z) = μ ^ k * ψ z := fun k ↦ by
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [pow_succ', mul_apply_eq_comp, hψ_eig, ih, pow_succ']
      ring
  have hex_u : ∃ u ∈ K, ψ (TauCeti.Complexification.ofReal u) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hsub : ∀ w ∈ {z : E | ∃ x ∈ K, ∃ y ∈ K, z = x - y},
        ψ (TauCeti.Complexification.ofReal w) = 0 := by
      rintro w ⟨x, hx, y, hy, rfl⟩
      have hof : TauCeti.Complexification.ofReal (x - y) =
          TauCeti.Complexification.ofReal x - TauCeti.Complexification.ofReal y := by
        ext <;> simp
      rw [hof, map_sub, hall x hx, hall y hy, sub_self]
    have hcont : Continuous (fun w : E ↦ ψ (TauCeti.Complexification.ofReal w)) :=
      (ψ.continuous.comp (TauCeti.Complexification.ofRealLI E).continuous).congr fun w ↦ by simp
    have huniv : {w : E | ψ (TauCeti.Complexification.ofReal w) = 0} = Set.univ :=
      Set.eq_univ_of_subset (closure_minimal hsub (isClosed_eq hcont continuous_const))
        hK.dense_sub.closure_eq
    have hre : ψ (TauCeti.Complexification.ofReal z₀.re) = 0 := by
      have h : z₀.re ∈ {w : E | ψ (TauCeti.Complexification.ofReal w) = 0} :=
        huniv.symm ▸ Set.mem_univ z₀.re
      exact h
    have him : ψ (TauCeti.Complexification.ofReal z₀.im) = 0 := by
      have h : z₀.im ∈ {w : E | ψ (TauCeti.Complexification.ofReal w) = 0} :=
        huniv.symm ▸ Set.mem_univ z₀.im
      exact h
    have hz₀_decomp : z₀ = TauCeti.Complexification.ofReal z₀.re +
        Complex.I • TauCeti.Complexification.ofReal z₀.im := by
      ext <;> simp
    rw [hz₀_decomp, map_add, map_smul, hre, him, smul_zero, add_zero] at hψ_z₀
    exact hψ_z₀ rfl
  obtain ⟨u, huK, hψu⟩ := hex_u
  have hψ_norm_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr fun h0 ↦ hψu (by simp [h0])
  refine ⟨u, huK, ‖ψ (TauCeti.Complexification.ofReal u)‖ / ‖ψ‖,
    div_pos (norm_pos_iff.mpr hψu) hψ_norm_pos, fun k ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ hψ_norm_pos]
  calc ‖ψ (TauCeti.Complexification.ofReal u)‖ * (gelfandRadius T) ^ k
      = ‖μ ^ k * ψ (TauCeti.Complexification.ofReal u)‖ := by
        rw [norm_mul, norm_pow, hμ_norm, mul_comm]
    _ = ‖ψ ((T.complexify ^ k) (TauCeti.Complexification.ofReal u))‖ := by rw [hψ_pow]
    _ = ‖ψ (TauCeti.Complexification.ofReal ((T ^ k) u))‖ := by
        rw [← complexify_pow, complexify_ofReal]
    _ ≤ ‖ψ‖ * ‖TauCeti.Complexification.ofReal ((T ^ k) u)‖ := ψ.le_opNorm _
    _ = ‖(T ^ k) u‖ * ‖ψ‖ := by rw [TauCeti.Complexification.norm_ofReal, mul_comm]

end KreinRutmanTotalCone

section KreinRutmanTotalConeHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Helper: perturbed Schauder fixed-point step on `coneTruncatedBall K 1`. -/
private lemma exists_perturbed_eigenvector_cone {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : MapsTo T K K)
    {u : E} (huK : u ∈ K) (hu0 : u ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ x ∈ K, ‖x‖ = 1 ∧ ∃ lam : ℝ, 0 < lam ∧ T x + ε • u = lam • x := by
  let C : Set E := coneTruncatedBall K 1
  have hC_closed : IsClosed C := isClosed_coneTruncatedBall hK 1
  have hC_conv : Convex ℝ C := convex_coneTruncatedBall hK 1
  have hC_ne : C.Nonempty := ⟨0, zero_mem_coneTruncatedBall hK zero_le_one⟩
  let g : E → E := fun x ↦ T x + ε • u
  have hT_cpt : IsCompact (closure (T '' C)) := by
    obtain ⟨M, hM_cpt, hM_sub⟩ := hT.image_closedBall_subset_compact 1
    refine hM_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ hM_cpt.isClosed)
    refine (Set.image_mono fun x hx ↦ ?_).trans hM_sub
    exact mem_closedBall_zero_iff.mpr (mem_coneTruncatedBall_iff.mp hx).2
  let M : Set E := (fun y ↦ y + ε • u) '' closure (T '' C)
  have hM_cpt : IsCompact M := hT_cpt.image (continuous_id.add continuous_const)
  have h0_notMem_M : (0 : E) ∉ M := by
    rintro ⟨y, hy, hy0⟩
    have hyK : y ∈ K := closure_minimal
      (Set.image_subset_iff.mpr fun x hx ↦ hpos (mem_coneTruncatedBall_iff.mp hx).1)
      hK.isClosed hy
    have hneg : -(ε • u) ∈ K := by
      have : -(ε • u) = y := (eq_neg_of_add_eq_zero_left hy0).symm
      rwa [this]
    have h0eq : ε • u = 0 := hK.eq_zero_of_neg_mem (hK.smul_mem hε.le huK) hneg
    exact hu0 ((smul_eq_zero.mp h0eq).resolve_left hε.ne')
  have hg_mem_M : ∀ x ∈ C, g x ∈ M := fun x hx ↦
    ⟨T x, subset_closure ⟨x, hx, rfl⟩, rfl⟩
  have hg_ne : ∀ x ∈ C, g x ≠ 0 := fun x hx h0 ↦ h0_notMem_M (h0 ▸ hg_mem_M x hx)
  let normUnit : E → E := fun w ↦ ‖w‖⁻¹ • w
  have hnormUnit_cont : ContinuousOn normUnit M := by
    refine ContinuousOn.smul ?_ continuousOn_id
    refine ContinuousOn.inv₀ continuous_norm.continuousOn fun w hw hnw ↦ ?_
    exact h0_notMem_M ((norm_eq_zero.mp hnw) ▸ hw)
  let F : E → E := fun x ↦ normUnit (g x)
  have hF_cont : ContinuousOn F C :=
    hnormUnit_cont.comp (T.continuous.add continuous_const).continuousOn hg_mem_M
  have hF_maps : MapsTo F C C := by
    intro x hx
    have hgxK : g x ∈ K :=
      hK.add_mem (hpos (mem_coneTruncatedBall_iff.mp hx).1) (hK.smul_mem hε.le huK)
    have hgx_ne : g x ≠ 0 := hg_ne x hx
    refine mem_coneTruncatedBall_iff.mpr ⟨hK.smul_mem (inv_nonneg.mpr (norm_nonneg _)) hgxK, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hgx_ne)]
  have hF_cpt : IsCompact (closure (F '' C)) := by
    have himg_cpt : IsCompact (normUnit '' M) := hM_cpt.image_of_continuousOn hnormUnit_cont
    refine himg_cpt.of_isClosed_subset isClosed_closure (closure_minimal ?_ himg_cpt.isClosed)
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨g x, hg_mem_M x hx, rfl⟩
  obtain ⟨x, hxC, hfix⟩ := TauCeti.schauderFixedPoint_closedConvex_continuousOn
    hC_closed hC_conv hC_ne hF_cont hF_maps hF_cpt
  have hgx_ne : g x ≠ 0 := hg_ne x hxC
  have hlam_pos : 0 < ‖g x‖ := norm_pos_iff.mpr hgx_ne
  have hnorm_x : ‖x‖ = 1 := by
    rw [← hfix.eq]
    change ‖‖g x‖⁻¹ • g x‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos),
      inv_mul_cancel₀ hlam_pos.ne']
  have heq : g x = ‖g x‖ • x := by
    have h1 : ‖g x‖⁻¹ • g x = x := hfix.eq
    calc g x = ‖g x‖ • (‖g x‖⁻¹ • g x) := by rw [smul_inv_smul₀ hlam_pos.ne']
      _ = ‖g x‖ • x := by rw [h1]
  exact ⟨x, (mem_coneTruncatedBall_iff.mp hxC).1, hnorm_x, ‖g x‖, hlam_pos, heq⟩

/-- Helper: for the perturbed eigenvector `T x + ε • u = lam • x`, one has
`gelfandRadius T ≤ lam`. -/
private lemma gelfandRadius_le_of_perturbed_eigenvector {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : MapsTo T K K)
    {u : E} (huK : u ∈ K) {c : ℝ} (hc : 0 < c)
    (hgrowth : ∀ k : ℕ, c * (gelfandRadius T) ^ k ≤ ‖(T ^ k) u‖)
    {x : E} {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam)
    (heq : T x + ε • u = lam • x) (hxK : x ∈ K) :
    gelfandRadius T ≤ lam := by
  set r : ℝ := gelfandRadius T
  have hiter : ∀ k : ℕ, lam ^ (k + 1) • x - ε • (T ^ k) u ∈ K := by
    intro k
    induction k with
    | zero =>
      have h0 : lam • x - ε • u = T x := by rw [← heq, add_sub_cancel_right]
      simpa [h0] using hpos hxK
    | succ k ih =>
      have h1 : T (lam ^ (k + 1) • x - ε • (T ^ k) u) ∈ K := hpos ih
      have h2 : (lam ^ (k + 1) * ε) • u ∈ K := hK.smul_mem (by positivity) huK
      have hsum := hK.add_mem h1 h2
      have hTk : T ((T ^ k) u) = (T ^ (k + 1)) u := by rw [pow_succ', mul_apply_eq_comp]
      have hrew : T (lam ^ (k + 1) • x - ε • (T ^ k) u) + (lam ^ (k + 1) * ε) • u =
          lam ^ (k + 2) • x - ε • (T ^ (k + 1)) u := by
        rw [map_sub, map_smul, map_smul, hTk]
        have h3 : lam ^ (k + 1) • T x + (lam ^ (k + 1) * ε) • u = lam ^ (k + 2) • x := by
          calc lam ^ (k + 1) • T x + (lam ^ (k + 1) * ε) • u
              = lam ^ (k + 1) • (T x + ε • u) := by rw [smul_add, mul_smul]
            _ = lam ^ (k + 1) • (lam • x) := by rw [heq]
            _ = lam ^ (k + 2) • x := by rw [smul_smul, ← pow_succ]
        rw [← h3]; abel
      rwa [hrew] at hsum
  by_contra hlt
  push Not at hlt
  have hr : 0 < r := hlam.trans hlt
  set q : ℝ := (lam + r) / 2 with hq_def
  have hlam_q : lam < q := by linarith [hq_def]
  have hq_r : q < r := by linarith [hq_def]
  have hq_pos : 0 < q := hlam.trans hlam_q
  -- Infinitely many indices `k ≥ 1` satisfy `q * ‖(T ^ (k - 1)) u‖ < ‖(T ^ k) u‖`.
  have hfreq : ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ 1 ≤ k ∧ q * ‖(T ^ (k - 1)) u‖ < ‖(T ^ k) u‖ := by
    intro N
    by_contra hnone
    push Not at hnone
    let N₀ : ℕ := max N 1
    have hstep : ∀ m : ℕ, ‖(T ^ (N₀ + m)) u‖ ≤ q ^ m * ‖(T ^ N₀) u‖ := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hle := hnone (N₀ + m + 1) (by omega) (by omega)
        have hsub : N₀ + m + 1 - 1 = N₀ + m := by omega
        rw [hsub] at hle
        calc ‖(T ^ (N₀ + (m + 1))) u‖ = ‖(T ^ (N₀ + m + 1)) u‖ := by ring_nf
          _ ≤ q * ‖(T ^ (N₀ + m)) u‖ := hle
          _ ≤ q * (q ^ m * ‖(T ^ N₀) u‖) := mul_le_mul_of_nonneg_left ih hq_pos.le
          _ = q ^ (m + 1) * ‖(T ^ N₀) u‖ := by rw [pow_succ', mul_assoc]
    have hgt1 : 1 < r / q := (one_lt_div hq_pos).mpr hq_r
    have hdiv_tendsto : Tendsto (fun m : ℕ ↦ (r / q) ^ m) atTop atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hgt1
    have hcr_pos : 0 < c * r ^ N₀ := by positivity
    obtain ⟨m, hm⟩ := (hdiv_tendsto.eventually_gt_atTop (‖(T ^ N₀) u‖ / (c * r ^ N₀))).exists
    have h1 : ‖(T ^ N₀) u‖ < (c * r ^ N₀) * (r / q) ^ m := by
      rwa [div_lt_iff₀ hcr_pos, mul_comm] at hm
    have h2 : c * r ^ (N₀ + m) ≤ q ^ m * ‖(T ^ N₀) u‖ := (hgrowth (N₀ + m)).trans (hstep m)
    have h3 : (c * r ^ N₀) * (r / q) ^ m ≤ ‖(T ^ N₀) u‖ := by
      rw [div_pow, mul_div_assoc', div_le_iff₀ (pow_pos hq_pos m)]
      calc c * r ^ N₀ * r ^ m = c * r ^ (N₀ + m) := by rw [pow_add, mul_assoc]
        _ ≤ q ^ m * ‖(T ^ N₀) u‖ := h2
        _ = ‖(T ^ N₀) u‖ * q ^ m := mul_comm _ _
    linarith
  choose next hnext_ge hnext_one hnext_lt using hfreq
  let kseq : ℕ → ℕ := Nat.rec (next 1) fun _ prev ↦ next (prev + 1)
  have hk_strict : StrictMono kseq := strictMono_nat_of_lt_succ fun j ↦
    Nat.lt_of_succ_le (hnext_ge (kseq j + 1))
  have hk_one : ∀ j : ℕ, 1 ≤ kseq j := fun j ↦ by
    cases j with
    | zero => exact hnext_one 1
    | succ j => exact hnext_one (kseq j + 1)
  have hk_lt : ∀ j : ℕ, q * ‖(T ^ (kseq j - 1)) u‖ < ‖(T ^ (kseq j)) u‖ := fun j ↦ by
    cases j with
    | zero => exact hnext_lt 1
    | succ j => exact hnext_lt (kseq j + 1)
  have hk_norm_pos : ∀ j : ℕ, 0 < ‖(T ^ (kseq j)) u‖ := fun j ↦
    lt_of_lt_of_le (by positivity : 0 < c * r ^ (kseq j)) (hgrowth (kseq j))
  let w : ℕ → E := fun j ↦ ‖(T ^ (kseq j)) u‖⁻¹ • (T ^ (kseq j - 1)) u
  have hw_bdd : ∀ j : ℕ, ‖w j‖ ≤ q⁻¹ := fun j ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hk_norm_pos j)),
      inv_mul_le_iff₀ (hk_norm_pos j), ← mul_le_mul_iff_left₀ hq_pos,
      mul_assoc, inv_mul_cancel₀ hq_pos.ne', mul_one, mul_comm]
    exact (hk_lt j).le
  have hTw : ∀ j : ℕ, T (w j) = ‖(T ^ (kseq j)) u‖⁻¹ • (T ^ (kseq j)) u := fun j ↦ by
    have hsucc : kseq j - 1 + 1 = kseq j := Nat.sub_add_cancel (hk_one j)
    rw [map_smul]
    congr 1
    calc T ((T ^ (kseq j - 1)) u) = (T ^ (kseq j - 1 + 1)) u := by
          rw [pow_succ', mul_apply_eq_comp]
      _ = (T ^ (kseq j)) u := by rw [hsucc]
  have hTw_mem : ∀ j : ℕ, T (w j) ∈ K := fun j ↦ by
    rw [hTw j]
    have hTk : ∀ m : ℕ, (T ^ m) u ∈ K := fun m ↦ by
      induction m with
      | zero => simpa using huK
      | succ m ih => rw [pow_succ', mul_apply_eq_comp]; exact hpos ih
    exact hK.smul_mem (inv_nonneg.mpr (norm_nonneg _)) (hTk (kseq j))
  have hTw_norm : ∀ j : ℕ, ‖T (w j)‖ = 1 := fun j ↦ by
    rw [hTw j, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hk_norm_pos j)),
      inv_mul_cancel₀ (hk_norm_pos j).ne']
  obtain ⟨v, ψ, hψ, hv_lim⟩ := hT.exists_subseq_tendsto hw_bdd
  have hvK : v ∈ K := hK.isClosed.mem_of_tendsto hv_lim (Eventually.of_forall fun j ↦ hTw_mem (ψ j))
  have hv_norm : ‖v‖ = 1 :=
    tendsto_nhds_unique hv_lim.norm (tendsto_const_nhds.congr fun j ↦ (hTw_norm (ψ j)).symm)
  have hv_ne : v ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
  let coeff : ℕ → ℝ := fun j ↦ lam ^ (kseq (ψ j) + 1) * ‖(T ^ (kseq (ψ j))) u‖⁻¹
  have hcoeff_tendsto : Tendsto coeff atTop (𝓝 0) := by
    refine squeeze_zero (g := fun j ↦ (lam / c) * (lam / r) ^ (kseq (ψ j)))
      (fun j ↦ by positivity) (fun j ↦ ?_) ?_
    · change lam ^ (kseq (ψ j) + 1) * ‖(T ^ (kseq (ψ j))) u‖⁻¹ ≤
        (lam / c) * (lam / r) ^ (kseq (ψ j))
      have hbound : ‖(T ^ (kseq (ψ j))) u‖⁻¹ ≤ (c * r ^ (kseq (ψ j)))⁻¹ :=
        inv_anti₀ (by positivity) (hgrowth (kseq (ψ j)))
      calc lam ^ (kseq (ψ j) + 1) * ‖(T ^ (kseq (ψ j))) u‖⁻¹
          ≤ lam ^ (kseq (ψ j) + 1) * (c * r ^ (kseq (ψ j)))⁻¹ :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
        _ = (lam / c) * (lam / r) ^ (kseq (ψ j)) := by
            rw [pow_succ, div_pow]; field_simp
    · have hlt1 : lam / r < 1 := (div_lt_one hr).mpr hlt
      have hpow0 : Tendsto (fun j ↦ (lam / r) ^ (kseq (ψ j))) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt1).comp
          ((hk_strict.comp hψ).tendsto_atTop)
      simpa using hpow0.const_mul (lam / c)
  have hseq_mem : ∀ j : ℕ, coeff j • x - ε • T (w (ψ j)) ∈ K := fun j ↦ by
    have hmem := hK.smul_mem (inv_nonneg.mpr (norm_nonneg ((T ^ (kseq (ψ j))) u)))
      (hiter (kseq (ψ j)))
    have hrew : ‖(T ^ (kseq (ψ j))) u‖⁻¹ •
        (lam ^ (kseq (ψ j) + 1) • x - ε • (T ^ (kseq (ψ j))) u) =
        coeff j • x - ε • T (w (ψ j)) := by
      rw [smul_sub, smul_smul, smul_smul, hTw (ψ j), smul_smul, mul_comm ε]
      simp only [coeff, mul_comm]
    rwa [hrew] at hmem
  have hseq_lim : Tendsto (fun j ↦ coeff j • x - ε • T (w (ψ j))) atTop (𝓝 (-(ε • v))) := by
    have h1 : Tendsto (fun j ↦ coeff j • x) atTop (𝓝 (0 : E)) := by
      simpa using hcoeff_tendsto.smul_const x
    have h2 : Tendsto (fun j ↦ ε • T (w (ψ j))) atTop (𝓝 (ε • v)) := hv_lim.const_smul ε
    simpa using h1.sub h2
  have hneg_v : -(ε • v) ∈ K := hK.isClosed.mem_of_tendsto hseq_lim (Eventually.of_forall hseq_mem)
  have h0eq : ε • v = 0 := hK.eq_zero_of_neg_mem (hK.smul_mem hε.le hvK) hneg_v
  exact hv_ne ((smul_eq_zero.mp h0eq).resolve_left hε.ne')

end KreinRutmanTotalConeHelpers

section KreinRutmanTotalConeMain

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Krein–Rutman theorem (primal eigenvector, total-cone version)**: a compact cone-preserving
operator `T` on a real Banach space with a total cone `K` and positive spectral radius
`r = gelfandRadius T > 0` admits a nonzero eigenvector `u ∈ K` with eigenvalue `r`. -/
theorem exists_mem_cone_eigenvector_gelfandRadius {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : MapsTo T K K)
    (hr : 0 < gelfandRadius T) :
    ∃ u ∈ K, u ≠ 0 ∧ T u = gelfandRadius T • u := by
  obtain ⟨u₀, hu₀K, c, hc, hgrowth⟩ := exists_cone_lower_growth_of_gelfandRadius_pos hK hT hr
  have hu₀_ne : u₀ ≠ 0 := by
    intro h0
    have h := hgrowth 0
    simp [h0] at h
    linarith
  have hstep : ∀ n : ℕ, ∃ x ∈ K, ‖x‖ = 1 ∧ ∃ lam : ℝ,
      gelfandRadius T ≤ lam ∧ T x + (1 / ((n : ℝ) + 1)) • u₀ = lam • x := fun n ↦ by
    have hε : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    obtain ⟨x, hxK, hx1, lam, hlam_pos, heq⟩ :=
      exists_perturbed_eigenvector_cone hK.1 hT hpos hu₀K hu₀_ne hε
    exact ⟨x, hxK, hx1, lam,
      gelfandRadius_le_of_perturbed_eigenvector hK.1 hT hpos hu₀K hc hgrowth hε hlam_pos heq hxK,
      heq⟩
  choose x hxK hx1 lam hlam_ge heq using hstep
  have hlam_le : ∀ n : ℕ, lam n ≤ ‖T‖ + ‖u₀‖ := fun n ↦ by
    have h1 : lam n = ‖lam n • x n‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans_le (hlam_ge n)), hx1 n, mul_one]
    rw [h1, ← heq n]
    calc ‖T (x n) + (1 / ((n : ℝ) + 1)) • u₀‖
        ≤ ‖T (x n)‖ + ‖(1 / ((n : ℝ) + 1)) • u₀‖ := norm_add_le _ _
      _ ≤ ‖T‖ * ‖x n‖ + (1 / ((n : ℝ) + 1)) * ‖u₀‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
          exact add_le_add (T.le_opNorm _) le_rfl
      _ ≤ ‖T‖ + ‖u₀‖ := by
          rw [hx1 n, mul_one]
          have hinv : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
          nlinarith [norm_nonneg u₀]
  obtain ⟨y, ψ₁, hψ₁, hTy_lim⟩ :=
    hT.exists_subseq_tendsto (R := 1) (u := x) (fun n ↦ (hx1 n).le)
  have hIcc : IsCompact (Set.Icc (gelfandRadius T) (‖T‖ + ‖u₀‖)) := isCompact_Icc
  obtain ⟨L, hL_mem, ψ₂, hψ₂, hL_lim⟩ :=
    hIcc.tendsto_subseq (x := fun n ↦ lam (ψ₁ n)) (fun n ↦ ⟨hlam_ge (ψ₁ n), hlam_le (ψ₁ n)⟩)
  let ψ : ℕ → ℕ := ψ₁ ∘ ψ₂
  have hψ_mono : StrictMono ψ := hψ₁.comp hψ₂
  have hTy_sub : Tendsto (fun n ↦ T (x (ψ n))) atTop (𝓝 y) :=
    hTy_lim.comp hψ₂.tendsto_atTop
  have hL_pos : 0 < L := hr.trans_le hL_mem.1
  have hε_lim : Tendsto (fun n ↦ (1 / (((ψ n : ℕ) : ℝ) + 1)) • u₀) atTop (𝓝 (0 : E)) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((ψ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ_mono.tendsto_atTop
    simpa using h0.smul_const u₀
  have hlamx_lim : Tendsto (fun n ↦ lam (ψ n) • x (ψ n)) atTop (𝓝 y) := by
    have hadd : Tendsto (fun n ↦ T (x (ψ n)) + (1 / (((ψ n : ℕ) : ℝ) + 1)) • u₀) atTop (𝓝 y) := by
      simpa using hTy_sub.add hε_lim
    exact hadd.congr fun n ↦ heq (ψ n)
  let u : E := L⁻¹ • y
  have hx_lim : Tendsto (fun n ↦ x (ψ n)) atTop (𝓝 u) := by
    have hinv_lim : Tendsto (fun n ↦ (lam (ψ n))⁻¹) atTop (𝓝 L⁻¹) :=
      hL_lim.inv₀ hL_pos.ne'
    have hprod := hinv_lim.smul hlamx_lim
    refine hprod.congr fun n ↦ ?_
    have hpos_n : lam (ψ n) ≠ 0 := (hr.trans_le (hlam_ge (ψ n))).ne'
    rw [inv_smul_smul₀ hpos_n]
  have huK : u ∈ K := hK.1.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun n ↦ hxK (ψ n))
  have hu_norm : ‖u‖ = 1 :=
    tendsto_nhds_unique hx_lim.norm (tendsto_const_nhds.congr fun n ↦ (hx1 (ψ n)).symm)
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; exact zero_ne_one hu_norm
  have hTu : T u = L • u := by
    have hTu_y : T u = y :=
      tendsto_nhds_unique ((T.continuous.tendsto u).comp hx_lim) hTy_sub
    rw [hTu_y]
    simp [u, smul_inv_smul₀ hL_pos.ne']
  have hL_le : L ≤ gelfandRadius T := by
    have heigC : T.complexify (TauCeti.Complexification.ofReal u) =
        (L : ℂ) • TauCeti.Complexification.ofReal u := by
      rw [complexify_ofReal, hTu]
      ext <;> simp
    have hneC : TauCeti.Complexification.ofReal u ≠ 0 := fun h0 ↦
      hu_ne (by simpa using congrArg TauCeti.Complexification.re h0)
    have hnorm_le := norm_le_gelfandRadius_of_eigenvalue_complexify hneC heigC
    simpa [abs_of_pos hL_pos] using hnorm_le
  have hL_eq : L = gelfandRadius T := le_antisymm hL_le hL_mem.1
  exact ⟨u, huK, hu_ne, hL_eq ▸ hTu⟩

/-- Helper: Neumann series resolvent `(lam • 1 - T)⁻¹` for `gelfandRadius T < lam` preserves `K`. -/
private lemma exists_positive_resolvent_of_gelfandRadius_lt {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ} (hlam : gelfandRadius T < lam) :
    ∃ R : E →L[ℝ] E,
      R * (lam • (1 : E →L[ℝ] E) - T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - T) * R = 1 ∧
      MapsTo R K K := by
  have hlam_pos : 0 < lam := (gelfandRadius_nonneg T).trans_lt hlam
  let S : E →L[ℝ] E := lam⁻¹ • T
  have hS_gr : gelfandRadius S < 1 := by
    rw [gelfandRadius_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hlam_pos)]
    exact (inv_mul_lt_iff₀ hlam_pos).mpr (by simpa using hlam)
  set ρ : ℝ := (gelfandRadius S + 1) / 2 with hρ_def
  have hρ_lt : ρ < 1 := by linarith [hρ_def]
  have hS_lt_ρ : gelfandRadius S < ρ := by linarith [hρ_def]
  have hρ_nonneg : 0 ≤ ρ := by linarith [hρ_def, gelfandRadius_nonneg S]
  obtain ⟨C, hC, hCpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt S hS_lt_ρ
  have hsumm_S : Summable (fun k : ℕ ↦ S ^ k) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hρ_nonneg hρ_lt).mul_left C) hCpow
  let R : E →L[ℝ] E := lam⁻¹ • (∑' k : ℕ, S ^ k)
  have hR_hasSum : HasSum (fun k : ℕ ↦ lam⁻¹ • S ^ k) R := hsumm_S.hasSum.const_smul lam⁻¹
  have hS0 : Tendsto (fun n : ℕ ↦ S ^ n) atTop (𝓝 0) :=
    squeeze_zero_norm hCpow <| by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_nonneg hρ_lt).const_mul C
  have h1S : Tendsto (fun n : ℕ ↦ (1 : E →L[ℝ] E) - S ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hS0
  have hmul_sub : (1 - S) * (∑' k : ℕ, S ^ k) = 1 :=
    tendsto_nhds_unique (hsumm_S.hasSum.mul_left (1 - S)).tendsto_sum_nat <|
      h1S.congr fun n ↦ by
        rw [← Finset.mul_sum]; simpa [neg_sub] using (mul_neg_geom_sum S n).symm
  have hsub_mul : (∑' k : ℕ, S ^ k) * (1 - S) = 1 :=
    tendsto_nhds_unique (hsumm_S.hasSum.mul_right (1 - S)).tendsto_sum_nat <|
      h1S.congr fun n ↦ by
        rw [← Finset.sum_mul]; simpa [neg_sub] using (geom_sum_mul_neg S n).symm
  have hlam_sub : lam • (1 : E →L[ℝ] E) - T = lam • (1 - S) := by
    simp only [S, smul_sub, smul_inv_smul₀ hlam_pos.ne']
  refine ⟨R, ?_, ?_, ?_⟩
  · rw [hlam_sub, smul_mul_assoc, mul_smul_comm, smul_smul, inv_mul_cancel₀ hlam_pos.ne',
      one_smul, hsub_mul]
  · rw [hlam_sub, smul_mul_assoc, mul_smul_comm, smul_smul, mul_inv_cancel₀ hlam_pos.ne',
      one_smul, hmul_sub]
  · intro z hzK
    have hSpos : MapsTo S K K := fun w hw ↦ hK.smul_mem (inv_nonneg.mpr hlam_pos.le) (hpos hw)
    have hSk : ∀ k : ℕ, (lam⁻¹ • S ^ k) z ∈ K := fun k ↦ by
      have hpow : (S ^ k) z ∈ K := by
        induction k with
        | zero => simpa using hzK
        | succ k ih => rw [pow_succ', mul_apply_eq_comp]; exact hSpos ih
      exact hK.smul_mem (inv_nonneg.mpr hlam_pos.le) hpow
    have hsum_z :
        Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range n, (lam⁻¹ • S ^ k) z) atTop (𝓝 (R z)) := by
      have heval : Continuous (fun L : E →L[ℝ] E ↦ L z) :=
        (ContinuousLinearMap.apply ℝ E z).continuous
      have hlim := (heval.tendsto R).comp hR_hasSum.tendsto_sum_nat
      exact hlim.congr fun n ↦ by simp
    refine hK.isClosed.mem_of_tendsto hsum_z (Eventually.of_forall fun n ↦ ?_)
    induction n with
    | zero => simpa using hK.zero_mem
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact hK.add_mem ih (hSk n)

/-- **Krein–Rutman theorem (dual eigenvector, total-cone version)**: a compact cone-preserving
operator `T` on a real Banach space with a total cone `K` and positive spectral radius
`r = gelfandRadius T > 0` admits a nonzero dual eigenvector `φ ∈ dualCone K` with
`precomp ℝ T φ = r • φ`. -/
theorem exists_mem_dualCone_eigenvector_gelfandRadius {K : Set E} (hK : IsTotalCone K)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : MapsTo T K K)
    (hr : 0 < gelfandRadius T) :
    ∃ φ ∈ dualCone K, φ ≠ 0 ∧
      ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ := by
  set r : ℝ := gelfandRadius T
  obtain ⟨u, huK, hu0, hTu⟩ := exists_mem_cone_eigenvector_gelfandRadius hK hT hpos hr
  change T u = r • u at hTu
  obtain ⟨ψ₀, hψ₀K, hψ₀u⟩ := hK.1.exists_dualCone_apply_pos huK hu0
  let lam : ℕ → ℝ := fun n ↦ r + 1 / ((n : ℝ) + 1)
  have hlam_gt : ∀ n : ℕ, r < lam n := fun n ↦ by
    dsimp only [lam]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hres : ∀ n : ℕ, ∃ R : E →L[ℝ] E,
      R * (lam n • (1 : E →L[ℝ] E) - T) = 1 ∧
      (lam n • (1 : E →L[ℝ] E) - T) * R = 1 ∧
      MapsTo R K K := fun n ↦
    exists_positive_resolvent_of_gelfandRadius_lt hK.1 hpos (hlam_gt n)
  choose R hR_left hR_right hR_pos using hres
  have hRu : ∀ n : ℕ, R n u = ((n : ℝ) + 1) • u := fun n ↦ by
    have h1 : (lam n • (1 : E →L[ℝ] E) - T) u = (1 / ((n : ℝ) + 1)) • u := by
      simp only [sub_apply, smul_apply, one_apply_eq_self, hTu, ← sub_smul, lam,
        add_sub_cancel_left]
    have h2 : R n ((lam n • (1 : E →L[ℝ] E) - T) u) = u := by
      have hmul := congrArg (fun L : E →L[ℝ] E ↦ L u) (hR_left n)
      simpa [mul_apply_eq_comp] using hmul
    rw [h1, map_smul] at h2
    have hpos_n : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc R n u = ((n : ℝ) + 1) • ((1 / ((n : ℝ) + 1)) • R n u) := by
          rw [smul_smul, one_div, mul_inv_cancel₀ hpos_n.ne', one_smul]
      _ = ((n : ℝ) + 1) • u := by rw [h2]
  let η : ℕ → StrongDual ℝ E := fun n ↦ ContinuousLinearMap.precomp ℝ (R n) ψ₀
  have hηK : ∀ n : ℕ, η n ∈ dualCone K := fun n ↦ mapsTo_precomp_dualCone (hR_pos n) hψ₀K
  have hη_lower : ∀ n : ℕ, ((n : ℝ) + 1) * (ψ₀ u / ‖u‖) ≤ ‖η n‖ := fun n ↦ by
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    have hval : η n u = ((n : ℝ) + 1) * ψ₀ u := by
      change ψ₀ (R n u) = _
      rw [hRu n, map_smul, smul_eq_mul]
    have hle : ((n : ℝ) + 1) * ψ₀ u ≤ ‖η n‖ * ‖u‖ := by
      calc ((n : ℝ) + 1) * ψ₀ u = |η n u| := by rw [hval, abs_of_pos (by positivity)]
        _ = ‖η n u‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖η n‖ * ‖u‖ := (η n).le_opNorm u
    rw [mul_div_assoc', div_le_iff₀ hu_norm_pos]
    exact hle
  have hη_norm_pos : ∀ n : ℕ, 0 < ‖η n‖ := fun n ↦ by
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    exact lt_of_lt_of_le (by positivity) (hη_lower n)
  let φ : ℕ → StrongDual ℝ E := fun n ↦ ‖η n‖⁻¹ • η n
  have hφK : ∀ n : ℕ, φ n ∈ dualCone K := fun n ↦
    smul_mem_dualCone (inv_nonneg.mpr (norm_nonneg _)) (hηK n)
  have hφ_norm : ∀ n : ℕ, ‖φ n‖ = 1 := fun n ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hη_norm_pos n)),
      inv_mul_cancel₀ (hη_norm_pos n).ne']
  have hpre_eq : ∀ n : ℕ,
      lam n • φ n - ContinuousLinearMap.precomp ℝ T (φ n) = ‖η n‖⁻¹ • ψ₀ := fun n ↦ by
    ext z
    have h1 : (lam n • η n - ContinuousLinearMap.precomp ℝ T (η n)) z = ψ₀ z := by
      simp only [sub_apply, smul_apply, precomp_apply, comp_apply, smul_eq_mul, η]
      have hmul := congrArg (fun L : E →L[ℝ] E ↦ L z) (hR_left n)
      have hrew : R n (lam n • z - T z) = z := by
        simpa [mul_apply_eq_comp] using hmul
      rw [← smul_eq_mul, ← map_smul, ← map_smul, ← map_sub, ← map_sub, hrew]
    simp only [φ, sub_apply, smul_apply, map_smul, smul_eq_mul] at h1 ⊢
    calc lam n * (‖η n‖⁻¹ * η n z) - ‖η n‖⁻¹ * (precomp ℝ T (η n)) z
        = ‖η n‖⁻¹ * (lam n * η n z - (precomp ℝ T (η n)) z) := by ring
      _ = ‖η n‖⁻¹ * ψ₀ z := by rw [h1]
  have hinv_tendsto : Tendsto (fun n : ℕ ↦ ‖η n‖⁻¹) atTop (𝓝 0) := by
    have htop : Tendsto (fun n : ℕ ↦ ‖η n‖) atTop atTop := by
      have hconst_pos : 0 < ψ₀ u / ‖u‖ := div_pos hψ₀u (norm_pos_iff.mpr hu0)
      have hlin : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (ψ₀ u / ‖u‖)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const hconst_pos
      exact tendsto_atTop_mono hη_lower hlin
    exact tendsto_inv_atTop_zero.comp htop
  obtain ⟨ω, ψ, hψ, hTφ_lim⟩ :=
    hT.precomp.exists_subseq_tendsto (R := 1) (u := φ) (fun n ↦ (hφ_norm n).le)
  have hlam_lim : Tendsto (fun n ↦ lam (ψ n)) atTop (𝓝 r) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (((ψ n : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hψ.tendsto_atTop
    simpa [lam] using tendsto_const_nhds.add h0
  have hdiff_lim : Tendsto (fun n ↦ lam (ψ n) • φ (ψ n) -
      ContinuousLinearMap.precomp ℝ T (φ (ψ n))) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n ↦ ‖η (ψ n)‖⁻¹ • ψ₀) atTop (𝓝 0) := by
      simpa using (hinv_tendsto.comp hψ.tendsto_atTop).smul_const ψ₀
    exact h0.congr fun n ↦ (hpre_eq (ψ n)).symm
  have hlamφ_lim : Tendsto (fun n ↦ lam (ψ n) • φ (ψ n)) atTop (𝓝 ω) := by
    have h := hdiff_lim.add hTφ_lim
    simpa using h
  let φ₀ : StrongDual ℝ E := r⁻¹ • ω
  have hφ_lim : Tendsto (fun n ↦ φ (ψ n)) atTop (𝓝 φ₀) := by
    have hinv_lam : Tendsto (fun n ↦ (lam (ψ n))⁻¹) atTop (𝓝 r⁻¹) := hlam_lim.inv₀ hr.ne'
    refine (hinv_lam.smul hlamφ_lim).congr fun n ↦ ?_
    rw [inv_smul_smul₀ (hr.trans (hlam_gt (ψ n))).ne']
  have hφ₀K : φ₀ ∈ dualCone K :=
    (isClosed_dualCone K).mem_of_tendsto hφ_lim (Eventually.of_forall fun n ↦ hφK (ψ n))
  have hφ₀_norm : ‖φ₀‖ = 1 :=
    tendsto_nhds_unique hφ_lim.norm (tendsto_const_nhds.congr fun n ↦ (hφ_norm (ψ n)).symm)
  have hφ₀_ne : φ₀ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hφ₀_norm; exact zero_ne_one hφ₀_norm
  have hTφ₀ : ContinuousLinearMap.precomp ℝ T φ₀ = r • φ₀ := by
    have hlim_eq : ContinuousLinearMap.precomp ℝ T φ₀ = ω :=
      tendsto_nhds_unique (((ContinuousLinearMap.precomp ℝ T).continuous.tendsto φ₀).comp hφ_lim)
        hTφ_lim
    rw [hlim_eq]
    simp [φ₀, smul_inv_smul₀ hr.ne']
  exact ⟨φ₀, hφ₀K, hφ₀_ne, hTφ₀⟩

/-- **Krein–Rutman theorem (weak / total-cone version)**: if `K` is a total cone in a real Banach
space `E` and `T : E →L[ℝ] E` is a compact operator preserving `K` with `r = gelfandRadius T > 0`,
then `r` is an eigenvalue of both `T` (with eigenvector in `K \ {0}`) and its dual adjoint
`precomp ℝ T` (with eigenvector in `dualCone K \ {0}`). -/
theorem kreinRutman_totalCone {K : Set E} (hK : IsTotalCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hpos : MapsTo T K K) (hr : 0 < gelfandRadius T) :
    (∃ u ∈ K, u ≠ 0 ∧ T u = gelfandRadius T • u) ∧
      (∃ φ ∈ dualCone K, φ ≠ 0 ∧ ContinuousLinearMap.precomp ℝ T φ = gelfandRadius T • φ) :=
  ⟨exists_mem_cone_eigenvector_gelfandRadius hK hT hpos hr,
    exists_mem_dualCone_eigenvector_gelfandRadius hK hT hpos hr⟩

end KreinRutmanTotalConeMain

/-! ### Part 4: Amann's strongly positive Krein–Rutman theorem -/

section KreinRutmanStronglyPositive

/-- Every strongly positive operator on a nontrivial real normed space with a solid cone has
strictly positive Gelfand spectral radius. (Neither compactness nor completeness is needed.) -/
theorem gelfandRadius_pos_of_isStronglyPositiveOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] {K : Set E} (hK : IsSolidCone K) {T : E →L[ℝ] E}
    (hsp : IsStronglyPositiveOp K T) :
    0 < gelfandRadius T := by
  obtain ⟨u₀, hu₀_int⟩ := hK.nonempty_interior
  have hu₀K : u₀ ∈ K := interior_subset hu₀_int
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hK.1.zero_notMem_interior (h0 ▸ hu₀_int)
  have hTu₀_int : T u₀ ∈ interior K := hsp u₀ hu₀K hu₀_ne
  obtain ⟨c, hc, hsub⟩ := exists_pos_smul_sub_mem_of_mem_interior hTu₀_int u₀
  have hpos : MapsTo T K K := hsp.mapsTo hK.1.zero_mem
  have hiter : ∀ k : ℕ, (T ^ k) u₀ - c ^ k • u₀ ∈ K := fun k ↦ by
    induction k with
    | zero => simpa using hK.1.zero_mem
    | succ k ih =>
      have h1 : T ((T ^ k) u₀ - c ^ k • u₀) ∈ K := hpos ih
      have h2 : c ^ k • (T u₀ - c • u₀) ∈ K := hK.1.smul_mem (by positivity) hsub
      have hsum := hK.1.add_mem h1 h2
      have hTk : T ((T ^ k) u₀) = (T ^ (k + 1)) u₀ := by rw [pow_succ', mul_apply_eq_comp]
      have hrew : T ((T ^ k) u₀ - c ^ k • u₀) + c ^ k • (T u₀ - c • u₀) =
          (T ^ (k + 1)) u₀ - c ^ (k + 1) • u₀ := by
        rw [map_sub, map_smul, hTk, smul_sub, smul_smul, pow_succ]
        abel
      rwa [hrew] at hsum
  obtain ⟨ψ, hψK, hψu₀⟩ := hK.1.exists_dualCone_apply_pos hu₀K hu₀_ne
  have hψ_pos : 0 < ‖ψ‖ := norm_pos_iff.mpr fun h0 ↦ by simp [h0] at hψu₀
  have hu₀_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀_ne
  let M : ℝ := ψ u₀ / (‖ψ‖ * ‖u₀‖)
  have hM_pos : 0 < M := by positivity
  have hpow_le : ∀ k : ℕ, M * c ^ k ≤ ‖T ^ k‖ := fun k ↦ by
    have h0 : 0 ≤ ψ ((T ^ k) u₀ - c ^ k • u₀) := hψK _ (hiter k)
    rw [map_sub, map_smul, smul_eq_mul, sub_nonneg] at h0
    have h1 : c ^ k * ψ u₀ ≤ ‖ψ‖ * ‖T ^ k‖ * ‖u₀‖ :=
      calc c ^ k * ψ u₀ ≤ ψ ((T ^ k) u₀) := h0
        _ ≤ ‖ψ ((T ^ k) u₀)‖ := le_abs_self _
        _ ≤ ‖ψ‖ * ‖(T ^ k) u₀‖ := ψ.le_opNorm _
        _ ≤ ‖ψ‖ * (‖T ^ k‖ * ‖u₀‖) := mul_le_mul_of_nonneg_left ((T ^ k).le_opNorm u₀)
            (norm_nonneg ψ)
        _ = ‖ψ‖ * ‖T ^ k‖ * ‖u₀‖ := by ring
    dsimp only [M]
    rw [div_mul_eq_mul_div, div_le_iff₀ (mul_pos hψ_pos hu₀_pos)]
    linarith
  have hc_le : c ≤ gelfandRadius T := by
    have hlim : Tendsto (fun k : ℕ ↦ M ^ (k : ℝ)⁻¹ * c) atTop (𝓝 c) := by
      simpa using (((Real.continuous_const_rpow hM_pos.ne').tendsto' 0 1 (Real.rpow_zero _)).comp
        tendsto_inv_atTop_nhds_zero_nat).mul_const c
    refine le_of_tendsto_of_tendsto hlim (tendsto_gelfandRadius T) ?_
    filter_upwards [eventually_ne_atTop 0] with k hk
    have h1 := Real.rpow_le_rpow (by positivity) (hpow_le k) (inv_nonneg.mpr (Nat.cast_nonneg k))
    rwa [Real.mul_rpow hM_pos.le (by positivity), Real.pow_rpow_inv_natCast hc.le hk] at h1
  exact hc.trans_le hc_le

/-- Helper: if `u ∈ interior K` is an eigenvector of a strongly positive operator with eigenvalue
`r > 0`, then every eigenvector of `T` for `r` is a scalar multiple of `u`. -/
private lemma exists_smul_eq_of_isStronglyPositiveOp {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : Set E} (hK : IsSolidCone K) {T : E →L[ℝ] E}
    (hsp : IsStronglyPositiveOp K T) {r : ℝ} (hr : 0 < r) {u : E} (hu_int : u ∈ interior K)
    (hTu : T u = r • u) {v : E} (hTv : T v = r • v) :
    ∃ c : ℝ, v = c • u := by
  have huK : u ∈ K := interior_subset hu_int
  have hcase : ∀ w : E, T w = r • w → -w ∉ K → ∃ c : ℝ, w = c • u := by
    intro w hTw hnw
    let S : Set ℝ := {t : ℝ | u - t • w ∈ K}
    have h0S : (0 : ℝ) ∈ S := by simpa [S] using huK
    have hS_bdd : BddAbove S := by
      by_contra hnot
      rw [bddAbove_def] at hnot
      push Not at hnot
      have hseq : ∀ n : ℕ, ∃ t : ℝ, (n : ℝ) + 1 < t ∧ u - t • w ∈ K := fun n ↦ by
        obtain ⟨y, hyS, hgt⟩ := hnot ((n : ℝ) + 1)
        exact ⟨y, hgt, hyS⟩
      choose t ht_gt ht_mem using hseq
      have ht_pos : ∀ n : ℕ, 0 < t n := fun n ↦ lt_trans (by positivity) (ht_gt n)
      have hdiv_mem : ∀ n : ℕ, (t n)⁻¹ • u - w ∈ K := fun n ↦ by
        have h := hK.1.smul_mem (inv_nonneg.mpr (ht_pos n).le) (ht_mem n)
        rwa [smul_sub, inv_smul_smul₀ (ht_pos n).ne'] at h
      have ht_top : Tendsto t atTop atTop :=
        tendsto_atTop_mono (fun n ↦ (ht_gt n).le)
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hlim : Tendsto (fun n ↦ (t n)⁻¹ • u - w) atTop (𝓝 (-w)) := by
        have h0 : Tendsto (fun n ↦ (t n)⁻¹ • u) atTop (𝓝 (0 : E)) := by
          simpa using (tendsto_inv_atTop_zero.comp ht_top).smul_const u
        simpa using h0.sub tendsto_const_nhds
      exact hnw (hK.1.isClosed.mem_of_tendsto hlim (Eventually.of_forall hdiv_mem))
    let t₀ : ℝ := sSup S
    have ht₀_mem : u - t₀ • w ∈ K := by
      have hcl : t₀ ∈ closure S := csSup_mem_closure ⟨0, h0S⟩ hS_bdd
      rw [mem_closure_iff_seq_limit] at hcl
      obtain ⟨tn, htnS, htn_lim⟩ := hcl
      have hlim : Tendsto (fun n ↦ u - tn n • w) atTop (𝓝 (u - t₀ • w)) :=
        tendsto_const_nhds.sub (htn_lim.smul_const w)
      exact hK.1.isClosed.mem_of_tendsto hlim (Eventually.of_forall htnS)
    have ht₀_notInt : u - t₀ • w ∉ interior K := by
      intro hint
      obtain ⟨δ, hδ, hmem⟩ := exists_pos_smul_sub_mem_of_mem_interior hint w
      have hmem' : u - (t₀ + δ) • w ∈ K := by
        rw [add_smul, sub_add_eq_sub_sub]
        exact hmem
      have hle : t₀ + δ ≤ t₀ := le_csSup hS_bdd hmem'
      linarith
    have hdiff_eig : T (u - t₀ • w) = r • (u - t₀ • w) := by
      rw [map_sub, map_smul, hTu, hTw, smul_sub, smul_comm t₀ r w]
    have hdiff_zero : u - t₀ • w = 0 := by
      by_contra hne
      have hTint : T (u - t₀ • w) ∈ interior K := hsp _ ht₀_mem hne
      rw [hdiff_eig] at hTint
      have hint : u - t₀ • w ∈ interior K := by
        simpa [inv_smul_smul₀ hr.ne'] using hK.smul_mem_interior (inv_pos.mpr hr) hTint
      exact ht₀_notInt hint
    have ht₀_ne : t₀ ≠ 0 := by
      intro h0
      rw [h0, zero_smul, sub_zero] at hdiff_zero
      exact ht₀_notInt (h0 ▸ (by simpa using hu_int))
    refine ⟨t₀⁻¹, ?_⟩
    have hu_eq : u = t₀ • w := sub_eq_zero.mp hdiff_zero
    rw [hu_eq, inv_smul_smul₀ ht₀_ne]
  by_cases hv0 : v = 0
  · exact ⟨0, by simp [hv0]⟩
  · by_cases hnv : -v ∉ K
    · exact hcase v hTv hnv
    · push Not at hnv
      have hv_notK : -(-v) ∉ K := by
        rw [neg_neg]
        exact fun hvK ↦ hv0 (hK.1.eq_zero_of_neg_mem hvK hnv)
      obtain ⟨c, hc⟩ := hcase (-v) (by rw [map_neg, hTv, smul_neg]) hv_notK
      exact ⟨-c, by rw [neg_smul, ← hc, neg_neg]⟩

/-- **Amann's strongly positive Krein–Rutman theorem**: let `K` be a solid cone in a nontrivial real
Banach space `E` and `T : E →L[ℝ] E` a compact strongly positive operator. Then
`r = gelfandRadius T` is strictly positive, is an algebraically simple eigenvalue of `T` (both
`eigenspace` and `maxGenEigenspace` have dimension `1`) with an eigenvector `u ∈ interior K`, admits
a strictly positive dual eigenvector `φ ∈ dualCone K`, and is the unique eigenvalue admitting a
nonzero eigenvector in `K` (which is unique up to a positive scalar multiple). -/
theorem kreinRutman_stronglyPositive {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [Nontrivial E] {K : Set E} (hK : IsSolidCone K) {T : E →L[ℝ] E}
    (hT : IsCompactOperator T) (hsp : IsStronglyPositiveOp K T) :
    let r := gelfandRadius T
    0 < r ∧
      (∃ u ∈ interior K, T u = r • u ∧
        (∀ v : E, T v = r • v → ∃ c : ℝ, v = c • u) ∧
        (∀ μ : ℝ, ∀ v ∈ K, v ≠ 0 → T v = μ • v → μ = r ∧ ∃ c : ℝ, 0 < c ∧ v = c • u)) ∧
      (∃ φ ∈ dualCone K, (∀ w ∈ K, w ≠ 0 → 0 < φ w) ∧
        ContinuousLinearMap.precomp ℝ T φ = r • φ) ∧
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap r) = 1 ∧
      Module.End.genEigenspace T.toLinearMap r 2 = Module.End.eigenspace T.toLinearMap r ∧
      Module.finrank ℝ (Module.End.maxGenEigenspace T.toLinearMap r) = 1 := by
  intro r
  have hr : 0 < r := gelfandRadius_pos_of_isStronglyPositiveOp hK hsp
  have hpos : MapsTo T K K := hsp.mapsTo hK.1.zero_mem
  obtain ⟨⟨u, huK, hu0, hTu⟩, ⟨φ, hφK, hφ0, hTφ⟩⟩ :=
    kreinRutman_totalCone hK.isTotalCone hT hpos hr
  change T u = r • u at hTu
  change ContinuousLinearMap.precomp ℝ T φ = r • φ at hTφ
  have hu_int : u ∈ interior K := by
    have hTu_int : T u ∈ interior K := hsp u huK hu0
    rw [hTu] at hTu_int
    simpa [inv_smul_smul₀ hr.ne'] using hK.smul_mem_interior (inv_pos.mpr hr) hTu_int
  have hφ_strict : ∀ w ∈ K, w ≠ 0 → 0 < φ w := fun w hw hw0 ↦ by
    have hTw_int : T w ∈ interior K := hsp w hw hw0
    have hpos_Tw : 0 < φ (T w) := dualCone_apply_pos_of_mem_interior hTw_int hφK hφ0
    have heval : φ (T w) = r * φ w := by
      have h := congrArg (fun f : StrongDual ℝ E ↦ f w) hTφ
      simpa [ContinuousLinearMap.precomp_apply] using h
    rw [heval] at hpos_Tw
    exact pos_of_mul_pos_right hpos_Tw hr.le
  have hspan : ∀ v : E, T v = r • v → ∃ c : ℝ, v = c • u := fun v hTv ↦
    exists_smul_eq_of_isStronglyPositiveOp hK hsp hr hu_int hTu hTv
  have huniq : ∀ μ : ℝ, ∀ v ∈ K, v ≠ 0 → T v = μ • v → μ = r ∧ ∃ c : ℝ, 0 < c ∧ v = c • u := by
    intro μ v hvK hv0 hTv
    have hφv_pos : 0 < φ v := hφ_strict v hvK hv0
    have hμr : μ * φ v = r * φ v := by
      calc μ * φ v = φ (μ • v) := by rw [map_smul, smul_eq_mul]
        _ = φ (T v) := by rw [hTv]
        _ = (ContinuousLinearMap.precomp ℝ T φ) v := rfl
        _ = r * φ v := by rw [hTφ]; rfl
    have hμ_eq : μ = r := mul_right_cancel₀ hφv_pos.ne' hμr
    obtain ⟨c, hc⟩ := hspan v (hμ_eq ▸ hTv)
    have hc_pos : 0 < c := by
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact hv0 (by simpa using hc)
      · have hnvK : -v ∈ K := by
          rw [hc, ← neg_smul]
          exact hK.1.smul_mem (neg_nonneg.mpr hlt.le) huK
        exact hv0 (hK.1.eq_zero_of_neg_mem hvK hnvK)
    exact ⟨hμ_eq, c, hc_pos, hc⟩
  have heig_eq_span : Module.End.eigenspace T.toLinearMap r = Submodule.span ℝ {u} := by
    ext v
    rw [Module.End.mem_eigenspace_iff, Submodule.mem_span_singleton]
    refine ⟨fun hv ↦ let ⟨c, hc⟩ := hspan v hv; ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ?_⟩
    rw [← hc]
    change T (c • u) = r • (c • u)
    rw [map_smul, hTu, smul_comm]
  have hfin_eig : Module.finrank ℝ (Module.End.eigenspace T.toLinearMap r) = 1 := by
    rw [heig_eq_span, finrank_span_singleton hu0]
  have hgen2 : Module.End.genEigenspace T.toLinearMap r 2 =
      Module.End.eigenspace T.toLinearMap r := by
    refine le_antisymm ?_ (by
      have hle : (1 : ℕ∞) ≤ 2 := by norm_num
      exact (Module.End.genEigenspace T.toLinearMap r).mono hle)
    intro w hw
    change w ∈ Module.End.genEigenspace T.toLinearMap r ((2 : ℕ) : ℕ∞) at hw
    rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, sq, mul_apply_eq_comp] at hw
    have hAw_eig : (T.toLinearMap - r • (1 : Module.End ℝ E)) w ∈
        Module.End.eigenspace T.toLinearMap r := by
      rw [Module.End.mem_eigenspace_iff]
      have h0 : T ((T.toLinearMap - r • 1) w) - r • (T.toLinearMap - r • 1) w = 0 := hw
      exact sub_eq_zero.mp h0
    obtain ⟨c, hc⟩ := hspan _ (Module.End.mem_eigenspace_iff.mp hAw_eig)
    have hφu_pos : 0 < φ u := hφ_strict u huK hu0
    have hc0 : c * φ u = 0 := by
      calc c * φ u = φ (c • u) := by rw [map_smul, smul_eq_mul]
        _ = φ (T w - r • w) := by rw [← hc]; rfl
        _ = φ (T w) - r * φ w := by rw [map_sub, map_smul, smul_eq_mul]
        _ = (ContinuousLinearMap.precomp ℝ T φ) w - r * φ w := rfl
        _ = 0 := by rw [hTφ]; simp
    have hc_eq : c = 0 := (mul_eq_zero.mp hc0).resolve_right hφu_pos.ne'
    rw [hc_eq, zero_smul] at hc
    rw [Module.End.mem_eigenspace_iff]
    exact sub_eq_zero.mp hc
  have hgen_all : ∀ n : ℕ, Module.End.genEigenspace T.toLinearMap r n ≤
      Module.End.eigenspace T.toLinearMap r := fun n ↦ by
    induction n with
    | zero =>
      rw [Nat.cast_zero, Module.End.genEigenspace_zero]
      exact bot_le
    | succ n ih =>
      rcases eq_or_ne n 0 with rfl | hn
      · simp [Module.End.eigenspace_def]
      · intro w hw
        rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, pow_succ,
          mul_apply_eq_comp] at hw
        have hstep : (T.toLinearMap - r • 1) w ∈ Module.End.genEigenspace T.toLinearMap r n :=
          Module.End.mem_genEigenspace_nat.mpr hw
        have hstep1 : (T.toLinearMap - r • 1) w ∈ Module.End.eigenspace T.toLinearMap r :=
          ih hstep
        have hw2 : w ∈ Module.End.genEigenspace T.toLinearMap r ((2 : ℕ) : ℕ∞) := by
          rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, sq, mul_apply_eq_comp]
          exact sub_eq_zero.mpr (Module.End.mem_eigenspace_iff.mp hstep1)
        exact hgen2 ▸ hw2
  have hmax_eq : Module.End.maxGenEigenspace T.toLinearMap r =
      Module.End.eigenspace T.toLinearMap r := by
    refine le_antisymm ?_ ((Module.End.genEigenspace T.toLinearMap r).mono le_top)
    intro w hw
    obtain ⟨n, hn⟩ := (Module.End.mem_maxGenEigenspace T.toLinearMap r w).mp hw
    exact hgen_all n (Module.End.mem_genEigenspace_nat.mpr hn)
  exact ⟨hr, ⟨u, hu_int, hTu, hspan, huniq⟩, ⟨φ, hφK, hφ_strict, hTφ⟩,
    hfin_eig, hgen2, hmax_eq ▸ hfin_eig⟩

end KreinRutmanStronglyPositive

end ContinuousLinearMap

/-! ### Part 5: Concrete `[Nontrivial]` positive and sharpness witnesses -/

section Witnesses

/-- The nonnegative orthant `{x : Fin 2 → ℝ | ∀ i, 0 ≤ x i}` in `Fin 2 → ℝ` is a solid cone,
with `![1, 1]` in its interior. -/
theorem nonnegCone_finTwo_isSolidCone :
    IsSolidCone {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} := by
  refine ⟨⟨?_, ?_, fun _ ↦ le_rfl, fun _ hc _ hx i ↦ mul_nonneg hc (hx i),
    fun x hx hnx ↦ funext fun i ↦ le_antisymm (neg_nonneg.mp (hnx i)) (hx i)⟩, ⟨![1, 1], ?_⟩⟩
  · have heq : {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} = ⋂ i : Fin 2, {x : Fin 2 → ℝ | 0 ≤ x i} := by
      ext x; simp
    rw [heq]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  · intro x hx y hy a b ha hb _ i
    exact add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i))
  · rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨1, zero_lt_one, fun (y : Fin 2 → ℝ) hy i ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hy
    have hle : |y i - (![1, 1] : Fin 2 → ℝ) i| ≤ ‖y - ![1, 1]‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_le_pi_norm (y - ![1, 1]) i
    have hlt : |y i - (![1, 1] : Fin 2 → ℝ) i| < 1 := hle.trans_lt hy
    have hval : (![1, 1] : Fin 2 → ℝ) i = 1 := by fin_cases i <;> rfl
    rw [hval] at hlt
    linarith [(abs_lt.mp hlt).1]

namespace ContinuousLinearMap

/-- Concrete positive witness for Amann's Krein–Rutman theorem on `Fin 2 → ℝ`: the symmetric
strictly positive matrix `[[2, 1], [1, 2]]` is compact and strongly positive on the nonnegative
orthant, with `gelfandRadius T = 3`, interior eigenvector `![1, 1]`, and `finrank = 1`. -/
theorem stronglyPositiveFinTwo_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsCompactOperator T ∧ IsStronglyPositiveOp K T ∧ gelfandRadius T = 3 ∧
      (![1, 1] : Fin 2 → ℝ) ∈ interior K ∧ T ![1, 1] = (3 : ℝ) • ![1, 1] ∧
      Module.finrank ℝ (Module.End.eigenspace T.toLinearMap 3) = 1 := by
  intro K
  let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![2 * v 0 + v 1, v 0 + 2 * v 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }
  have hT_cpt : IsCompactOperator T := isCompactOperator_of_locallyCompactSpace_dom T
  have hmem_int : ∀ w : Fin 2 → ℝ, (∀ i, 0 < w i) → w ∈ interior K := fun w hw ↦ by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    let δ : ℝ := min (w 0) (w 1)
    have hδ : 0 < δ := lt_min (hw 0) (hw 1)
    refine ⟨δ, hδ, fun (y : Fin 2 → ℝ) hy i ↦ ?_⟩
    rw [mem_ball, dist_eq_norm] at hy
    have hle : |y i - w i| ≤ ‖y - w‖ := by
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (y - w) i
    have hlt : |y i - w i| < δ := hle.trans_lt hy
    have hwi : δ ≤ w i := by fin_cases i <;> [exact min_le_left _ _; exact min_le_right _ _]
    linarith [(abs_lt.mp hlt).1]
  have hsp : IsStronglyPositiveOp K T := by
    intro x hx hx0
    have hsum_pos : 0 < x 0 + x 1 := by
      by_contra hle
      push Not at hle
      have hx0' : x 0 = 0 := by linarith [hx 0, hx 1]
      have hx1' : x 1 = 0 := by linarith [hx 0, hx 1]
      exact hx0 (funext fun i ↦ by fin_cases i <;> assumption)
    refine hmem_int (T x) fun i ↦ ?_
    fin_cases i
    · change 0 < 2 * x 0 + x 1; linarith [hx 0]
    · change 0 < x 0 + 2 * x 1; linarith [hx 1]
  have h11_int : (![1, 1] : Fin 2 → ℝ) ∈ interior K :=
    hmem_int ![1, 1] fun i ↦ by fin_cases i <;> norm_num
  have hT11 : T ![1, 1] = (3 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;> simp [T] <;> norm_num
  have hnorm_le : ‖T‖ ≤ 3 := by
    refine opNorm_le_bound T (by norm_num) fun v ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have h0 : |v 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 0
    have h1 : |v 1| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm v 1
    fin_cases i
    · change |2 * v 0 + v 1| ≤ 3 * ‖v‖
      calc |2 * v 0 + v 1| ≤ |2 * v 0| + |v 1| := abs_add_le _ _
        _ = 2 * |v 0| + |v 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * ‖v‖ := by linarith
    · change |v 0 + 2 * v 1| ≤ 3 * ‖v‖
      calc |v 0 + 2 * v 1| ≤ |v 0| + |2 * v 1| := abs_add_le _ _
        _ = |v 0| + 2 * |v 1| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * ‖v‖ := by linarith
  have hgr_ge : 3 ≤ gelfandRadius T := by
    have h11_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0
    have heigC : T.complexify (TauCeti.Complexification.ofReal ![1, 1]) =
        (3 : ℂ) • TauCeti.Complexification.ofReal ![1, 1] := by
      rw [complexify_ofReal, hT11]
      ext <;> simp
    have hneC : TauCeti.Complexification.ofReal (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
      h11_ne (by simpa using congrArg TauCeti.Complexification.re h0)
    simpa using norm_le_gelfandRadius_of_eigenvalue_complexify hneC heigC
  have hgr : gelfandRadius T = 3 := le_antisymm ((gelfandRadius_le_norm T).trans hnorm_le) hgr_ge
  have hkr := kreinRutman_stronglyPositive nonnegCone_finTwo_isSolidCone hT_cpt hsp
  have hfin : Module.finrank ℝ (Module.End.eigenspace T.toLinearMap 3) = 1 := by
    have h := hkr.2.2.2.1
    rw [hgr] at h
    exact h
  exact ⟨T, hT_cpt, hsp, hgr, h11_int, hT11, hfin⟩

/-- Negative / sharpness witness 1: the nilpotent shift `N (x₀, x₁) = (x₁, 0)` on `Fin 2 → ℝ`
is compact and preserves the nonnegative orthant, yet fails strong positivity and has
`gelfandRadius N = 0`, showing both `gelfandRadius T > 0` and strong positivity are sharp. -/
theorem nilpotentFinTwo_not_stronglyPositive_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsCompactOperator N ∧ MapsTo N K K ∧ gelfandRadius N = 0 ∧ ¬ IsStronglyPositiveOp K N := by
  intro K
  let N : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![v 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  have hN_sq : N ^ 2 = 0 := by
    ext v i; rw [sq, mul_apply_eq_comp]; fin_cases i <;> simp [N]
  have hgr : gelfandRadius N = 0 := by
    have hpow := gelfandRadius_pow_of_ne_zero N (by decide : (2 : ℕ) ≠ 0)
    rw [hN_sq, gelfandRadius_zero] at hpow
    nlinarith [gelfandRadius_nonneg N]
  have hmaps : MapsTo N K K := fun v hv i ↦ by
    fin_cases i
    · exact hv 1
    · exact le_rfl
  have hnot_sp : ¬ IsStronglyPositiveOp K N := by
    intro hsp
    have hvK : (![1, 0] : Fin 2 → ℝ) ∈ K := fun i ↦ by fin_cases i <;> norm_num
    have hv0 : (![1, 0] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0
    have h0int : N ![1, 0] ∈ interior K := hsp ![1, 0] hvK hv0
    have hN10 : N ![1, 0] = 0 := by ext i; fin_cases i <;> simp [N]
    rw [hN10] at h0int
    exact nonnegCone_finTwo_isSolidCone.1.zero_notMem_interior h0int
  exact ⟨N, isCompactOperator_of_locallyCompactSpace_dom N, hmaps, hgr, hnot_sp⟩

/-- Negative / sharpness witness 2: the planar quarter-turn `J (x₀, x₁) = (-x₁, x₀)` on
`Fin 2 → ℝ` is compact with `gelfandRadius J = 1 > 0`, yet fails cone invariance on the
nonnegative orthant and has no real eigenvector with eigenvalue `1`. -/
theorem rotationFinTwo_not_mapsTo_nonnegCone_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      IsCompactOperator J ∧ gelfandRadius J = 1 ∧ ¬ MapsTo J K K ∧
      ∀ u : Fin 2 → ℝ, u ≠ 0 → J u ≠ (1 : ℝ) • u := by
  intro K
  let J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![-(v 1), v 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp }
  have hJ_sq : J ^ 2 = -1 := by
    ext v i; rw [sq, mul_apply_eq_comp]; fin_cases i <;> simp [J]
  have hgr : gelfandRadius J = 1 := by
    have hpow := gelfandRadius_pow_of_ne_zero J (by decide : (2 : ℕ) ≠ 0)
    rw [hJ_sq, gelfandRadius_neg, gelfandRadius_one] at hpow
    nlinarith [gelfandRadius_nonneg J]
  have hnot_maps : ¬ MapsTo J K K := by
    intro hmaps
    have h01 : (![0, 1] : Fin 2 → ℝ) ∈ K := fun i ↦ by fin_cases i <;> norm_num
    have hneg : (0 : ℝ) ≤ (J ![0, 1]) 0 := hmaps h01 0
    norm_num [J] at hneg
  have hno_eig : ∀ u : Fin 2 → ℝ, u ≠ 0 → J u ≠ (1 : ℝ) • u := by
    intro u hu0 heq
    have h0 : -(u 1) = u 0 := by simpa [J] using congrArg (fun f : Fin 2 → ℝ ↦ f 0) heq
    have h1 : u 0 = u 1 := by simpa [J] using congrArg (fun f : Fin 2 → ℝ ↦ f 1) heq
    exact hu0 (funext fun i ↦ by fin_cases i <;> simp <;> linarith)
  exact ⟨J, isCompactOperator_of_locallyCompactSpace_dom J, hgr, hnot_maps, hno_eig⟩

end ContinuousLinearMap

end Witnesses

end
