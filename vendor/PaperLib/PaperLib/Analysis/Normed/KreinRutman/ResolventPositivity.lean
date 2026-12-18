module

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

public import PaperLib.Analysis.Normed.KreinRutman.Theorem

/-!
# Resolvent Positivity Beyond the Spectral Radius

For a bounded linear operator `T : E →L[ℝ] E` on a real Banach space preserving a proper closed
convex cone `K : Set E`, the Neumann series `(lam • 1 - T)⁻¹ = lam⁻¹ • ∑' k, (lam⁻¹ • T) ^ k`
converges in operator norm whenever `gelfandRadius T < lam` and maps `K` into itself because `K`
is closed under nonnegative scaling, addition, and limits. Consequently, whenever some vector
`y ∉ K` satisfies `lam • y - T y ∈ K`, or more generally whenever `lam • 1 - T` fails to admit a
cone-preserving bounded two-sided inverse, one necessarily has `lam ≤ gelfandRadius T`.

## Main declarations

* `ContinuousLinearMap.exists_positive_resolvent_of_gelfandRadius_lt`: existence of a
  cone-preserving bounded two-sided inverse to `lam • 1 - T` for every `lam > gelfandRadius T`.
* `ContinuousLinearMap.le_gelfandRadius_of_not_mapsTo_resolvent`: contrapositive lower
  spectral-radius bound when `lam • 1 - T` admits no cone-preserving bounded two-sided inverse.
* `ContinuousLinearMap.le_gelfandRadius_of_sub_apply_mem_cone_not_mem`: lower spectral-radius
  bound `lam ≤ gelfandRadius T` from `y ∉ K` and `lam • y - T y ∈ K`.
* Concrete witnesses on `Fin 2 → ℝ`:
  - `ContinuousLinearMap.positiveOpFinTwo_resolventPositivity_witness`
  - `ContinuousLinearMap.rotationFinTwo_resolventPositivity_sharpness_witness`
  - `ContinuousLinearMap.positiveOpFinTwo_notMem_cone_sharpness_witness`
-/

@[expose] public section

open Filter Set Topology

namespace ContinuousLinearMap

section ResolventPositivity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Neumann resolvent positivity beyond the spectral radius**: if `T` preserves a proper closed
convex cone `K` on a real Banach space and `gelfandRadius T < lam`, then `lam • 1 - T` admits a
bounded two-sided inverse `R` that also maps `K` into `K`. -/
theorem exists_positive_resolvent_of_gelfandRadius_lt {K : Set E} (hK : IsProperConvexCone K)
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

/-- **Contrapositive lower spectral-radius bound from absence of a positive resolvent**: if `T`
preserves a proper closed convex cone `K` on a real Banach space and `lam • 1 - T` has no
bounded two-sided inverse preserving `K`, then `lam ≤ gelfandRadius T`. -/
theorem le_gelfandRadius_of_not_mapsTo_resolvent {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ}
    (hnot : ¬ ∃ R : E →L[ℝ] E,
      R * (lam • (1 : E →L[ℝ] E) - T) = 1 ∧
      (lam • (1 : E →L[ℝ] E) - T) * R = 1 ∧
      MapsTo R K K) :
    lam ≤ gelfandRadius T := by
  by_contra hlt
  push Not at hlt
  exact hnot (exists_positive_resolvent_of_gelfandRadius_lt hK hpos hlt)

/-- **Lower spectral-radius bound from cone-boundary inversion failure**: if `T` preserves a proper
closed convex cone `K` on a real Banach space and some `y ∉ K` satisfies `lam • y - T y ∈ K`,
then `lam ≤ gelfandRadius T`. -/
theorem le_gelfandRadius_of_sub_apply_mem_cone_not_mem {K : Set E} (hK : IsProperConvexCone K)
    {T : E →L[ℝ] E} (hpos : MapsTo T K K) {lam : ℝ} {y : E} (hyK : y ∉ K)
    (hsub : lam • y - T y ∈ K) :
    lam ≤ gelfandRadius T := by
  refine le_gelfandRadius_of_not_mapsTo_resolvent hK hpos ?_
  rintro ⟨R, hR_left, -, hR_pos⟩
  have hRy : R (lam • y - T y) = y := by
    have hmul := congrArg (fun L : E →L[ℝ] E ↦ L y) hR_left
    simpa [mul_apply_eq_comp] using hmul
  exact hyK (hRy ▸ hR_pos hsub)

end ResolventPositivity

section Witnesses

private noncomputable def posSymmFinTwoOp : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ![2 * v 0 + v 1, v 0 + 2 * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma posSymmFinTwoOp_mapsTo :
    MapsTo posSymmFinTwoOp {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} {x : Fin 2 → ℝ | ∀ i, 0 ≤ x i} := by
  intro x hx i
  fin_cases i
  · change 0 ≤ 2 * x 0 + x 1; linarith [hx 0, hx 1]
  · change 0 ≤ x 0 + 2 * x 1; linarith [hx 0, hx 1]

private lemma posSymmFinTwoOp_gelfandRadius : gelfandRadius posSymmFinTwoOp = 3 := by
  have hT11 : posSymmFinTwoOp ![1, 1] = (3 : ℝ) • ![1, 1] := by
    ext i; fin_cases i <;> simp [posSymmFinTwoOp] <;> norm_num
  have hnorm_le : ‖posSymmFinTwoOp‖ ≤ 3 := by
    refine opNorm_le_bound posSymmFinTwoOp (by norm_num) fun v ↦ ?_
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
  have hgr_ge : 3 ≤ gelfandRadius posSymmFinTwoOp := by
    have h11_ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by
      simpa using congrArg (fun f : Fin 2 → ℝ ↦ f 0) h0
    have heigC : posSymmFinTwoOp.complexify (TauCeti.Complexification.ofReal ![1, 1]) =
        (3 : ℂ) • TauCeti.Complexification.ofReal ![1, 1] := by
      rw [complexify_ofReal, hT11]
      ext <;> simp
    have hneC : TauCeti.Complexification.ofReal (![1, 1] : Fin 2 → ℝ) ≠ 0 := fun h0 ↦
      h11_ne (by simpa using congrArg TauCeti.Complexification.re h0)
    simpa using norm_le_gelfandRadius_of_eigenvalue_complexify hneC heigC
  exact le_antisymm ((gelfandRadius_le_norm posSymmFinTwoOp).trans hnorm_le) hgr_ge

/-- Concrete positive witness on `Fin 2 → ℝ`: the nonnegative orthant `K` is a proper closed
convex cone, the symmetric positive operator `T (x₀, x₁) = (2 x₀ + x₁, x₀ + 2 x₁)` preserves `K`
with `gelfandRadius T = 3`, admits `y = (-2, -1) ∉ K` with `(2 : ℝ) • y - T y ∈ K` giving
`2 ≤ gelfandRadius T` and no `K`-preserving resolvent at `lam = 2`, while at `lam = 4` it admits
a `K`-preserving bounded two-sided inverse to `4 • 1 - T`. -/
theorem positiveOpFinTwo_resolventPositivity_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), ∃ y : Fin 2 → ℝ,
      IsProperConvexCone K ∧ MapsTo T K K ∧
      T ![1, 0] = ![2, 1] ∧ T ![0, 1] = ![1, 2] ∧
      gelfandRadius T = 3 ∧ y ∉ K ∧ (2 : ℝ) • y - T y ∈ K ∧ (2 : ℝ) ≤ gelfandRadius T ∧
      (¬ ∃ R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        R * ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) = 1 ∧
        ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) * R = 1 ∧
        MapsTo R K K) ∧
      (∃ R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        R * ((4 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) = 1 ∧
        ((4 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - T) * R = 1 ∧
        MapsTo R K K) := by
  intro K
  have hK : IsProperConvexCone K := nonnegCone_finTwo_isSolidCone.isProperConvexCone
  let y : Fin 2 → ℝ := ![-2, -1]
  have hyK : y ∉ K := fun hy ↦ by
    have h0 := hy 0
    norm_num [y] at h0
  have hsub : (2 : ℝ) • y - posSymmFinTwoOp y ∈ K := fun i ↦ by
    fin_cases i
    · change 0 ≤ 2 * y 0 - (2 * y 0 + y 1); norm_num [y]
    · change 0 ≤ 2 * y 1 - (y 0 + 2 * y 1); norm_num [y]
  have hle : (2 : ℝ) ≤ gelfandRadius posSymmFinTwoOp :=
    le_gelfandRadius_of_sub_apply_mem_cone_not_mem hK posSymmFinTwoOp_mapsTo hyK hsub
  have hno2 : ¬ ∃ R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      R * ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - posSymmFinTwoOp) = 1 ∧
      ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - posSymmFinTwoOp) * R = 1 ∧
      MapsTo R K K := by
    rintro ⟨R, hR_left, -, hR_pos⟩
    have hRy : R ((2 : ℝ) • y - posSymmFinTwoOp y) = y := by
      have hmul := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L y) hR_left
      simpa [mul_apply_eq_comp] using hmul
    exact hyK (hRy ▸ hR_pos hsub)
  have hres4 := exists_positive_resolvent_of_gelfandRadius_lt hK posSymmFinTwoOp_mapsTo
    (lam := 4) (by rw [posSymmFinTwoOp_gelfandRadius]; norm_num)
  refine ⟨posSymmFinTwoOp, y, hK, posSymmFinTwoOp_mapsTo, ?_, ?_,
    posSymmFinTwoOp_gelfandRadius, hyK, hsub, hle, hno2, hres4⟩
  · ext i; fin_cases i <;> simp [posSymmFinTwoOp]
  · ext i; fin_cases i <;> simp [posSymmFinTwoOp]

/-- Sharpness witness failing cone invariance on `Fin 2 → ℝ`: the planar quarter-turn
`J (x₀, x₁) = (-x₁, x₀)` has `gelfandRadius J = 1`, fails `MapsTo J K K`, admits `y = (-1, 2) ∉ K`
with `(2 : ℝ) • y - J y ∈ K` while `¬ ((2 : ℝ) ≤ gelfandRadius J)`, and admits no `K`-preserving
bounded two-sided inverse to `2 • 1 - J` despite `gelfandRadius J < 2`. -/
theorem rotationFinTwo_resolventPositivity_sharpness_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ J : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), ∃ y : Fin 2 → ℝ,
      IsProperConvexCone K ∧ ¬ MapsTo J K K ∧
      J ![1, 0] = ![0, 1] ∧ J ![0, 1] = ![-1, 0] ∧
      gelfandRadius J = 1 ∧ y ∉ K ∧ (2 : ℝ) • y - J y ∈ K ∧
      ¬ ((2 : ℝ) ≤ gelfandRadius J) ∧
      (¬ ∃ R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
        R * ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - J) = 1 ∧
        ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - J) * R = 1 ∧
        MapsTo R K K) := by
  intro K
  have hK : IsProperConvexCone K := nonnegCone_finTwo_isSolidCone.isProperConvexCone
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
  let y : Fin 2 → ℝ := ![-1, 2]
  have hyK : y ∉ K := fun hy ↦ by
    have h0 := hy 0
    norm_num [y] at h0
  have hsub : (2 : ℝ) • y - J y ∈ K := fun i ↦ by
    fin_cases i
    · change 0 ≤ 2 * y 0 - (-(y 1)); norm_num [y]
    · change 0 ≤ 2 * y 1 - y 0; norm_num [y]
  have hnot_le : ¬ ((2 : ℝ) ≤ gelfandRadius J) := by
    rw [hgr]; norm_num
  have hno2 : ¬ ∃ R : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ),
      R * ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - J) = 1 ∧
      ((2 : ℝ) • (1 : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) - J) * R = 1 ∧
      MapsTo R K K := by
    rintro ⟨R, hR_left, -, hR_pos⟩
    have hRy : R ((2 : ℝ) • y - J y) = y := by
      have hmul := congrArg (fun L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ L y) hR_left
      simpa [mul_apply_eq_comp] using hmul
    exact hyK (hRy ▸ hR_pos hsub)
  refine ⟨J, y, hK, hnot_maps, ?_, ?_, hgr, hyK, hsub, hnot_le, hno2⟩
  · ext i; fin_cases i <;> simp [J]
  · ext i; fin_cases i <;> simp [J]

/-- Sharpness witness failing `y ∉ K` on `Fin 2 → ℝ`: for the cone-preserving operator
`T (x₀, x₁) = (2 x₀ + x₁, x₀ + 2 x₁)` with `gelfandRadius T = 3`, the cone element `y = ![1, 1] ∈ K`
satisfies `(4 : ℝ) • y - T y ∈ K`, yet `¬ ((4 : ℝ) ≤ gelfandRadius T)`. -/
theorem positiveOpFinTwo_notMem_cone_sharpness_witness :
    let K : Set (Fin 2 → ℝ) := {x | ∀ i, 0 ≤ x i}
    ∃ T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ), ∃ y : Fin 2 → ℝ,
      IsProperConvexCone K ∧ MapsTo T K K ∧
      T ![1, 0] = ![2, 1] ∧ T ![0, 1] = ![1, 2] ∧
      gelfandRadius T = 3 ∧ y ∈ K ∧ (4 : ℝ) • y - T y ∈ K ∧
      ¬ ((4 : ℝ) ≤ gelfandRadius T) := by
  intro K
  have hK : IsProperConvexCone K := nonnegCone_finTwo_isSolidCone.isProperConvexCone
  let y : Fin 2 → ℝ := ![1, 1]
  have hyK : y ∈ K := fun i ↦ by fin_cases i <;> norm_num [y]
  have hsub : (4 : ℝ) • y - posSymmFinTwoOp y ∈ K := fun i ↦ by
    fin_cases i
    · change 0 ≤ 4 * y 0 - (2 * y 0 + y 1); norm_num [y]
    · change 0 ≤ 4 * y 1 - (y 0 + 2 * y 1); norm_num [y]
  have hnot_le : ¬ ((4 : ℝ) ≤ gelfandRadius posSymmFinTwoOp) := by
    rw [posSymmFinTwoOp_gelfandRadius]; norm_num
  refine ⟨posSymmFinTwoOp, y, hK, posSymmFinTwoOp_mapsTo, ?_, ?_,
    posSymmFinTwoOp_gelfandRadius, hyK, hsub, hnot_le⟩
  · ext i; fin_cases i <;> simp [posSymmFinTwoOp]
  · ext i; fin_cases i <;> simp [posSymmFinTwoOp]

end Witnesses

end ContinuousLinearMap

end
