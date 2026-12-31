/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.Topology.Algebra.InfiniteSum.Module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Compact
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Cone

/-!
# The coupled resolvent as a Neumann series

Lam–Lou, §3.2 (pp. 63–64), elliptic systems (3.11). With `D` the diagonal operator of the
scalar resolvents and `P` the (nonnegative) coupling matrix acting by multiplication, the
system resolvent is `T = (1 − D P)⁻¹ D = ∑ₙ (D P)ⁿ D`, for `‖D P‖ < 1`. It is characterized by
`φ = T f ⟺ φ = D (f + P φ)`, it is positive if `D` and `P` are, and compact if `D` is.

## Main definitions

* `neumannResolvent D P = (∑' n, (D * P) ^ n) * D`.
* `diagCLM R`: `(D φ)_j = R_j φ_j` on `C(S)^K`; `mulCLM C`: `(P φ)_j = ∑_l C_{jl} φ_l`.

## Main statements

* `eq_neumannResolvent_iff`, `neumannResolvent_mem`, `isCompactOperator_neumannResolvent`.
* `isCompactOperator_diagCLM`, `norm_diagCLM_le`.
* `neumannResolvent_image_subset_interior`: strong positivity when every `R_j` is strongly
  positive and the coupling pattern `{(j, l) : C_{jl} ≢ 0}` is irreducible.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.2.
-/

public section

open Set Filter Topology

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

section Abstract

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The Neumann-series resolvent `T = (∑ₙ (D P)ⁿ) D = (1 − D P)⁻¹ D`. -/
@[expose] noncomputable def neumannResolvent (D P : X →L[ℝ] X) : X →L[ℝ] X :=
  (∑' n : ℕ, (D * P) ^ n) * D

omit [CompleteSpace X] in
theorem clm_mul_apply (A B : X →L[ℝ] X) (x : X) : (A * B) x = A (B x) := rfl

omit [CompleteSpace X] in
theorem clm_sub_one_apply (A : X →L[ℝ] X) (x : X) : (1 - A) x = x - A x := rfl

/-- **Characterization of the Neumann resolvent:** `φ = T f ⟺ φ = D (f + P φ)`. -/
theorem eq_neumannResolvent_iff {D P : X →L[ℝ] X} (h : ‖D * P‖ < 1) (f φ : X) :
    φ = neumannResolvent D P f ↔ φ = D (f + P φ) := by
  set A := D * P with hA
  have hl := mul_neg_geom_series A h
  have hr := geom_series_mul_neg A h
  set G := ∑' n : ℕ, A ^ n with hG
  have hDP : ∀ y, D (f + P y) = D f + A y := fun y => by
    rw [map_add, hA, clm_mul_apply]
  have hT : neumannResolvent D P f = G (D f) := rfl
  rw [hDP, hT]
  constructor
  · intro hφ
    have e := congrArg (fun T : X →L[ℝ] X => T (D f)) hl
    simp only [clm_mul_apply, clm_sub_one_apply] at e
    rw [← hφ] at e
    change φ - A φ = D f at e
    rw [← e]
    abel
  · intro hφ
    have e := congrArg (fun T : X →L[ℝ] X => T φ) hr
    simp only [clm_mul_apply, clm_sub_one_apply] at e
    have : φ - A φ = D f := by
      nth_rw 1 [hφ]
      abel
    rw [this] at e
    exact e.symm

/-- The Neumann resolvent solves `T f = D (f + P (T f))`. -/
theorem neumannResolvent_apply_eq {D P : X →L[ℝ] X} (h : ‖D * P‖ < 1) (f : X) :
    neumannResolvent D P f = D (f + P (neumannResolvent D P f)) :=
  (eq_neumannResolvent_iff h f _).1 rfl

/-- **Positivity of the Neumann resolvent:** if `D` and `P` map the cone `K` into itself, so
does `T = ∑ₙ (D P)ⁿ D`. -/
theorem neumannResolvent_mem {K : Set X} (hK : IsCone K) {D P : X →L[ℝ] X} (h : ‖D * P‖ < 1)
    (hD : ∀ x ∈ K, D x ∈ K) (hP : ∀ x ∈ K, P x ∈ K) {x : X} (hx : x ∈ K) :
    neumannResolvent D P x ∈ K := by
  set A := D * P with hA
  have hpow : ∀ n : ℕ, ∀ y ∈ K, (A ^ n) y ∈ K := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ', clm_mul_apply, hA, clm_mul_apply]
      exact hD _ (hP _ (ih y hy))
  have hs : HasSum (fun n : ℕ => (A ^ n) (D x)) ((∑' n : ℕ, A ^ n) (D x)) :=
    (ContinuousLinearMap.apply ℝ X (D x)).hasSum (summable_geometric_of_norm_lt_one h).hasSum
  have hsum : ∀ n : ℕ, ∑ i ∈ Finset.range n, (A ^ i) (D x) ∈ K := by
    intro n
    induction n with
    | zero => simpa using cone_zero_mem hK
    | succ n ih =>
      rw [Finset.sum_range_succ]
      exact cone_add_mem hK ih (hpow n _ (hD x hx))
  exact hK.1.1.mem_of_tendsto hs.tendsto_sum_nat (Eventually.of_forall hsum)

/-- `T f − D f ∈ K` for `f ∈ K` (the first term of the series). -/
theorem neumannResolvent_sub_mem {K : Set X} (hK : IsCone K) {D P : X →L[ℝ] X}
    (h : ‖D * P‖ < 1) (hD : ∀ x ∈ K, D x ∈ K) (hP : ∀ x ∈ K, P x ∈ K) {x : X} (hx : x ∈ K) :
    neumannResolvent D P x - D x ∈ K := by
  have e := neumannResolvent_apply_eq h x
  have : neumannResolvent D P x - D x = D (P (neumannResolvent D P x)) := by
    nth_rw 1 [e]
    rw [map_add]
    abel
  rw [this]
  exact hD _ (hP _ (neumannResolvent_mem hK h hD hP hx))

omit [CompleteSpace X] in
/-- **Compactness of the Neumann resolvent** if `D` is compact. -/
theorem isCompactOperator_neumannResolvent {D : X →L[ℝ] X} (P : X →L[ℝ] X)
    (hD : IsCompactOperator D) : IsCompactOperator (neumannResolvent D P) :=
  hD.clm_comp (∑' n : ℕ, (D * P) ^ n)

end Abstract

section System

variable {S : Type*} [TopologicalSpace S] {K : ℕ}

/-- The diagonal operator `(D φ)_j = R_j φ_j` on `C(S)^K`. -/
@[expose] noncomputable def diagCLM (R : Fin K → C(S, ℝ) →L[ℝ] C(S, ℝ)) :
    (Fin K → C(S, ℝ)) →L[ℝ] (Fin K → C(S, ℝ)) :=
  ContinuousLinearMap.pi fun j => (R j).comp (ContinuousLinearMap.proj j)

theorem diagCLM_apply (R : Fin K → C(S, ℝ) →L[ℝ] C(S, ℝ)) (φ : Fin K → C(S, ℝ)) (j : Fin K) :
    diagCLM R φ j = R j (φ j) := rfl

variable [CompactSpace S]

/-- The multiplication operator `(P φ)_j = ∑_l C_{jl} φ_l` on `C(S)^K`. -/
@[expose] noncomputable def mulCLM (C : Fin K → Fin K → C(S, ℝ)) :
    (Fin K → C(S, ℝ)) →L[ℝ] (Fin K → C(S, ℝ)) :=
  ContinuousLinearMap.pi fun j =>
    ∑ l, (ContinuousLinearMap.mul ℝ C(S, ℝ) (C j l)).comp (ContinuousLinearMap.proj l)

theorem mulCLM_apply (C : Fin K → Fin K → C(S, ℝ)) (φ : Fin K → C(S, ℝ)) (j : Fin K) :
    mulCLM C φ j = ∑ l, C j l * φ l := by
  simp [mulCLM]

theorem mulCLM_apply_apply (C : Fin K → Fin K → C(S, ℝ)) (φ : Fin K → C(S, ℝ)) (j : Fin K)
    (x : S) : mulCLM C φ j x = ∑ l, C j l x * φ l x := by
  rw [mulCLM_apply, ContinuousMap.coe_sum, Finset.sum_apply]
  rfl

omit [CompactSpace S] in
/-- The diagonal operator of compact operators is compact. -/
theorem isCompactOperator_diagCLM {R : Fin K → C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hR : ∀ j, IsCompactOperator (R j)) : IsCompactOperator (diagCLM R) := by
  choose L hL hLn using hR
  refine ⟨univ.pi L, isCompact_univ_pi hL, ?_⟩
  have : diagCLM R ⁻¹' univ.pi L = ⋂ j, (fun φ : Fin K → C(S, ℝ) => R j (φ j)) ⁻¹' L j := by
    ext φ
    simp [diagCLM_apply]
  rw [this]
  refine iInter_mem.2 fun j => ?_
  have hc : Tendsto (fun φ : Fin K → C(S, ℝ) => φ j) (𝓝 0) (𝓝 0) :=
    (continuous_apply j).tendsto' 0 0 rfl
  exact hc (hLn j)

/-- `‖D‖ ≤ ε` if every `‖R_j‖ ≤ ε`. -/
theorem norm_diagCLM_le {R : Fin K → C(S, ℝ) →L[ℝ] C(S, ℝ)} {ε : ℝ} (hε : 0 ≤ ε)
    (hR : ∀ j, ‖R j‖ ≤ ε) : ‖diagCLM R‖ ≤ ε := by
  refine (diagCLM R).opNorm_le_bound hε fun φ => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
  rw [diagCLM_apply]
  exact ((R j).le_opNorm _).trans (mul_le_mul (hR j) (norm_le_pi_norm φ j) (norm_nonneg _) hε)

omit [CompactSpace S] in
/-- The diagonal operator of positive operators is positive. -/
theorem diagCLM_mem {R : Fin K → C(S, ℝ) →L[ℝ] C(S, ℝ)}
    (hR : ∀ j (f : C(S, ℝ)), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ R j f x) {φ : Fin K → C(S, ℝ)}
    (hφ : φ ∈ sysCone S K) : diagCLM R φ ∈ sysCone S K :=
  fun j x => hR j (φ j) (hφ j) x

/-- Multiplication by a nonnegative matrix is positive. -/
theorem mulCLM_mem {C : Fin K → Fin K → C(S, ℝ)} (hC : ∀ j l x, 0 ≤ C j l x)
    {φ : Fin K → C(S, ℝ)} (hφ : φ ∈ sysCone S K) : mulCLM C φ ∈ sysCone S K := by
  intro j x
  rw [mulCLM_apply_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (hC j l x) (hφ l x)

/-- **Strong positivity of the coupled resolvent under irreducibility.** If every `R_j` maps
nonnegative nonzero functions to strictly positive functions, `C ≥ 0`, and the pattern
`{(j, l) : C_{jl}(x) > 0 for some x}` is irreducible (every nonempty set of components that
contains `j` whenever it contains some `l` with `C_{jl} ≢ 0` is everything), then
`T = (1 − D P)⁻¹ D` maps `K \ {0}` into the interior of `K`. -/
theorem neumannResolvent_image_subset_interior {R : Fin K → C(S, ℝ) →L[ℝ] C(S, ℝ)}
    {C : Fin K → Fin K → C(S, ℝ)}
    (hR : ∀ j (f : C(S, ℝ)), (∀ x, 0 ≤ f x) → f ≠ 0 → ∀ x, 0 < R j f x)
    (hC : ∀ j l x, 0 ≤ C j l x)
    (hirr : ∀ J : Set (Fin K), J.Nonempty →
      (∀ j l, l ∈ J → (∃ x, 0 < C j l x) → j ∈ J) → J = univ)
    (h : ‖diagCLM R * mulCLM C‖ < 1) :
    neumannResolvent (diagCLM R) (mulCLM C) '' (sysCone S K \ {0}) ⊆
      interior (sysCone S K) := by
  have hR0 : ∀ j (f : C(S, ℝ)), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ R j f x := by
    intro j f hf x
    by_cases h0 : f = 0
    · simp [h0]
    · exact (hR j f hf h0 x).le
  -- a nonnegative function that is positive somewhere is mapped to a positive function
  have hpos : ∀ j (g : C(S, ℝ)), (∀ x, 0 ≤ g x) → (∃ x, 0 < g x) → ∀ x, 0 < R j g x := by
    rintro j g hg ⟨x₀, hx₀⟩
    refine hR j g hg fun h0 => ?_
    rw [h0] at hx₀
    exact lt_irrefl _ hx₀
  refine image_diff_subset_interior_sysCone fun f hf hf0 => ?_
  set φ := neumannResolvent (diagCLM R) (mulCLM C) f with hφdef
  have hφK : φ ∈ sysCone S K :=
    neumannResolvent_mem isCone_sysCone h (fun _ => diagCLM_mem hR0) (fun _ => mulCLM_mem hC) hf
  have heq : ∀ j, φ j = R j (f j + mulCLM C φ j) := fun j =>
    congrFun (neumannResolvent_apply_eq h f) j
  have hPφ : ∀ j x, 0 ≤ mulCLM C φ j x := fun j x => mulCLM_mem hC hφK j x
  have hg : ∀ j x, 0 ≤ (f j + mulCLM C φ j) x := fun j x => by
    rw [ContinuousMap.add_apply]; exact add_nonneg (hf j x) (hPφ j x)
  set J : Set (Fin K) := {j | ∀ x, 0 < φ j x} with hJ
  have hJne : J.Nonempty := by
    obtain ⟨l, hl⟩ : ∃ l, f l ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hf0 (funext hc)
    obtain ⟨x₀, hx₀⟩ : ∃ x₀, f l x₀ ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hl (ContinuousMap.ext hc)
    refine ⟨l, fun x => ?_⟩
    rw [heq l]
    refine hpos l _ (hg l) ⟨x₀, ?_⟩ x
    rw [ContinuousMap.add_apply]
    have := lt_of_le_of_ne (hf l x₀) (Ne.symm hx₀)
    linarith [hPφ l x₀]
  have hJcl : ∀ j l, l ∈ J → (∃ x, 0 < C j l x) → j ∈ J := by
    rintro j l hl ⟨x₀, hx₀⟩ x
    rw [heq j]
    refine hpos j _ (hg j) ⟨x₀, ?_⟩ x
    rw [ContinuousMap.add_apply, mulCLM_apply_apply]
    have h1 : C j l x₀ * φ l x₀ ≤ ∑ m, C j m x₀ * φ m x₀ :=
      Finset.single_le_sum (f := fun m => C j m x₀ * φ m x₀)
        (fun m _ => mul_nonneg (hC j m x₀) (hφK m x₀)) (Finset.mem_univ l)
    have h2 : 0 < C j l x₀ * φ l x₀ := mul_pos hx₀ (hl x₀)
    linarith [hf j x₀]
  have hJu := hirr J hJne hJcl
  intro j x
  have : j ∈ J := hJu ▸ mem_univ j
  exact this x

end System

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
