/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Resolvent
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.DimZero
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Construct
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Neumann
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Spectral

/-!
# The coupled resolvent in dimension zero, and for every dimension

For `N = 0` the only domain is the point `Ω = {0}` (empty boundary), strong solutions of
`L_j u_j = f_j` are `0 = f_j(0)` (`isObliqueStrongSolution_dim_zero_iff`), and (3.11) is the
matrix problem `−C(0) φ = μ φ`. The resolvent `(k − C(0))⁻¹` is the same Neumann series with
`D = (k + M)⁻¹ I`, so `SysResolvent` exists without the PDE theory. Together with
`exists_sysResolvent` (`N ≥ 1`) this gives `exists_sysResolvent_of_pos` for every `N`.

## Main statements

* `exists_sysResolvent_dim_zero`, `exists_sysResolvent_of_pos`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.2.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- **The coupled resolvent family in dimension zero.** -/
theorem exists_sysResolvent_dim_zero {K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin 0))}
    [CompactSpace (closure Ω)]
    {a : Fin K → EuclideanSpace ℝ (Fin 0) → Matrix (Fin 0) (Fin 0) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin 0) → EuclideanSpace ℝ (Fin 0)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin 0) → ℝ}
    {C : EuclideanSpace ℝ (Fin 0) → Matrix (Fin K) (Fin K) ℝ} (hΩ : Ω = univ)
    (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) :
    Nonempty (SysResolvent Ω a b C p p0) := by
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 0)) ∈ Ω := hΩ ▸ mem_univ _
  have h0c : (0 : EuclideanSpace ℝ (Fin 0)) ∈ closure Ω := subset_closure h0Ω
  set o : closure Ω := ⟨0, h0c⟩
  have hpt : ∀ x : closure Ω, x = o := fun x => Subtype.ext (eq_zero_dim_zero _)
  have hsolc : ∀ j (u f : EuclideanSpace ℝ (Fin 0) → ℝ),
      IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) u f ↔ f 0 = 0 := by
    intro j u f
    rw [isObliqueStrongSolution_dim_zero_iff hΩ]
    constructor <;> intro h <;> linarith
  -- the coupling matrix
  set M : ℝ := ∑ j, |C 0 j j| with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  let Cp : Fin K → Fin K → C(closure Ω, ℝ) := fun j l =>
    ContinuousMap.const _ (C 0 j l + if j = l then M else 0)
  have hCp : ∀ j l (x : closure Ω), Cp j l x = C 0 j l + if j = l then M else 0 :=
    fun _ _ _ => rfl
  have hCpnn : ∀ j l x, 0 ≤ Cp j l x := by
    intro j l x
    rw [hCp]
    by_cases hjl : j = l
    · subst hjl
      rw [show (if j = j then M else 0) = M by simp]
      have : |C 0 j j| ≤ M := Finset.single_le_sum (f := fun i => |C 0 i i|)
        (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      linarith [neg_abs_le (C 0 j j)]
    · rw [show (if j = l then M else 0) = 0 by simp [hjl], add_zero]
      exact hcoop j l hjl 0 h0Ω
  set P := mulCLM Cp with hP
  have hPw : ∀ (W : Fin K → C(closure Ω, ℝ)) j (x : closure Ω),
      P W j x = ∑ l, C 0 j l * W l x + M * W j x := by
    intro W j x
    rw [hP, mulCLM_apply_apply]
    simp only [hCp, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  -- the diagonal `(k + M)⁻¹ I`
  let D : ℝ → (Fin K → C(closure Ω, ℝ)) →L[ℝ] (Fin K → C(closure Ω, ℝ)) :=
    fun k => diagCLM fun _ => (k + M)⁻¹ • (1 : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
  have hDapp : ∀ k (W : Fin K → C(closure Ω, ℝ)) j (x : closure Ω),
      D k W j x = (k + M)⁻¹ * W j x := fun _ _ _ _ => rfl
  set k₀ : ℝ := 2 * (‖P‖ + 1) - M with hk₀
  have hkM : ∀ k ≥ k₀, 0 < k + M := fun k hk => by linarith [norm_nonneg P]
  have hDP : ∀ k ≥ k₀, ‖D k * P‖ < 1 := by
    intro k hk
    have hpos := hkM k hk
    have hD : ‖D k‖ ≤ (k + M)⁻¹ := norm_diagCLM_le (inv_pos.2 hpos).le fun _ =>
      ((k + M)⁻¹ • (1 : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))).opNorm_le_bound
        (inv_pos.2 hpos).le fun f => by
          change ‖(k + M)⁻¹ • f‖ ≤ _
          rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hpos).le]
    calc ‖D k * P‖ ≤ ‖D k‖ * ‖P‖ := (D k).opNorm_comp_le P
      _ ≤ (k + M)⁻¹ * ‖P‖ := by gcongr
      _ < 1 := by
        rw [inv_mul_lt_iff₀ hpos, mul_one]
        linarith [norm_nonneg P]
  have hRpos : ∀ k ≥ k₀, ∀ (_ : Fin K) (f : C(closure Ω, ℝ)), (∀ x, 0 ≤ f x) → f ≠ 0 →
      ∀ x, 0 < ((k + M)⁻¹ • (1 : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))) f x := by
    intro k hk _ f hf h0 x
    change 0 < (k + M)⁻¹ * f x
    refine mul_pos (inv_pos.2 (hkM k hk)) (lt_of_le_of_ne (hf x) fun hx => h0 ?_)
    ext y
    rw [hpt y, ← hpt x, ← hx, ContinuousMap.zero_apply]
  have hDpos : ∀ k ≥ k₀, ∀ f ∈ sysCone (closure Ω) K, D k f ∈ sysCone (closure Ω) K :=
    fun k hk f hf j x => by
      rw [hDapp]
      exact mul_nonneg (inv_pos.2 (hkM k hk)).le (hf j x)
  have hPpos : ∀ f ∈ sysCone (closure Ω) K, P f ∈ sysCone (closure Ω) K :=
    fun f hf => mulCLM_mem hCpnn hf
  -- compactness: `C(Ω̄)` is finite dimensional
  have : Finite (closure Ω) := Finite.of_subsingleton
  have : FiniteDimensional ℝ C(closure Ω, ℝ) :=
    FiniteDimensional.of_injective (ContinuousMap.coeFnLinearMap ℝ (M := ℝ))
      DFunLike.coe_injective
  have hid : IsCompactOperator (id : C(closure Ω, ℝ) → C(closure Ω, ℝ)) :=
    (isCompactOperator_id_iff_finiteDimensional (𝕜 := ℝ)).2 inferInstance
  refine ⟨⟨k₀, fun k => neumannResolvent (D k) P, fun k hk => ?_, fun k hk f hf => ?_,
    ?_, ?_, ?_, ?_⟩⟩
  · exact isCompactOperator_neumannResolvent P
      (isCompactOperator_diagCLM fun _ => hid.comp_clm _)
  · exact neumannResolvent_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hf
  · intro k hk w g hw F hF
    let W : Fin K → C(closure Ω, ℝ) := fun j => ⟨fun x => w j x, (hw j).1.domRestrict⟩
    have hWeq : W = neumannResolvent (D k) P F := by
      refine (eq_neumannResolvent_iff (hDP k hk) F W).2 ?_
      funext j
      ext x
      change w j x = (k + M)⁻¹ * (F j x + P W j x)
      rw [hPw, hpt x]
      have h1 := (hsolc j _ _).1 (hw j)
      have h2 := hF j 0 h0Ω
      change w j 0 = (k + M)⁻¹ * (F j o + (∑ l, C 0 j l * w l 0 + M * w j 0))
      rw [h2]
      field_simp [(hkM k hk).ne']
      linarith
    intro j x
    rw [← hWeq]
    rfl
  · intro k hk F
    set φ := neumannResolvent (D k) P F with hφ
    have hφeq := neumannResolvent_apply_eq (hDP k hk) F
    refine ⟨fun j => extendClosure Ω (φ j), fun j x => extendClosure_of_mem _ x.2,
      fun j => (hsolc j _ _).2 ?_⟩
    have e : φ j o = (k + M)⁻¹ * (F j o + P φ j o) :=
      congrArg (fun Φ : Fin K → C(closure Ω, ℝ) => Φ j o) hφeq
    rw [hPw] at e
    simp only [extendClosure_of_mem _ h0c]
    change ∑ l, C 0 j l * φ l o + (F j o - k * φ j o) = 0
    have hk' := (hkM k hk).ne'
    field_simp at e
    linarith
  · intro hK k hk
    set j₀ : Fin K := ⟨0, hK⟩
    set x : Fin K → C(closure Ω, ℝ) := Pi.single j₀ 1 with hxdef
    have hxK : x ∈ sysCone (closure Ω) K := by
      intro j y
      by_cases hj : j = j₀
      · subst hj; simp [hxdef]
      · simp [hxdef, hj]
    have h10 : (1 : C(closure Ω, ℝ)) ≠ 0 := fun h =>
      one_ne_zero (congrArg (fun G : C(closure Ω, ℝ) => G o) h)
    have hx0 : x ≠ 0 := fun h => h10 (by simpa [hxdef] using congrFun h j₀)
    have hsub := neumannResolvent_sub_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hxK
    refine lt_of_lt_of_le (inv_pos.2 (hkM k hk)) (le_gelfandRadius_of_sub_mem isCone_sysCone
      (fun _ _ h1 h2 => norm_le_of_mem_sysCone h1 h2)
      (fun f hf => neumannResolvent_mem isCone_sysCone (hDP k hk) (hDpos k hk) hPpos hf)
      hxK hx0 (inv_pos.2 (hkM k hk)).le ?_)
    intro j y
    have h1 := hsub j y
    simp only [Pi.sub_apply, ContinuousMap.sub_apply, hDapp] at h1
    simpa only [Pi.sub_apply, ContinuousMap.sub_apply, Pi.smul_apply, ContinuousMap.smul_apply,
      smul_eq_mul] using h1
  · intro hirr k hk
    refine neumannResolvent_image_subset_interior (hRpos k hk) hCpnn
      (fun J hJ hcl => hirr J hJ fun j l hl hjl ⟨y, hy, hpos⟩ => hcl j l hl ⟨o, ?_⟩) (hDP k hk)
    rw [hCp, show (if j = l then M else 0) = 0 by simp [hjl], add_zero, ← eq_zero_dim_zero y]
    exact hpos

/-- **The coupled resolvent family for every dimension** (`K ≥ 1`; for `N ≥ 1` with `p_j`,
`p_j^0` Lipschitz on `∂Ω`; for `N = 0` these hypotheses are vacuous). -/
theorem exists_sysResolvent_of_pos {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
    [CompactSpace (closure Ω)]
    {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ} (hK : 0 < K)
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hC : ContinuousOn C (closure Ω)) (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) :
    Nonempty (SysResolvent Ω a b C p p0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact exists_sysResolvent_dim_zero
      (eq_univ_dim_zero (setting_isConnected (hset ⟨0, hK⟩)).nonempty) hcoop
  · exact exists_sysResolvent hset hN hp hp0 hC hcoop

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
