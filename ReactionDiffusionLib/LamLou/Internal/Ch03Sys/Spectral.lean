/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.AppB.IsTotalCone
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Abstract
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_3
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Neumann
import PaperLib.Analysis.Normed.ComplexificationSpectrum

/-!
# Weak principal eigenvalue from a family of positive resolvents

Lam–Lou, Theorem 3.2.4 (p. 63): for a cooperative elliptic system, "`λ_1` has the least real part
among all eigenvalues of (3.11), and the corresponding eigenfunction can be chosen componentwise
nonnegative". Here this is proved abstractly from the resolvents `T_k = (𝓛 + k)⁻¹`, `k ≥ k₀`, on a
real Banach space with a total normal cone: each `T_k` is compact and positive with `r(T_k) > 0`,
and the resolvent eigenpairs (`IsResolventEigen`) do not depend on `k`. The weak Krein–Rutman
theorem (Theorem 1.3.3) gives `λ_k = r(T_k)⁻¹ − k` with a nonnegative eigenvector; comparing
two shifts shows that `λ_k` does not depend on `k`; and `‖(μ + k)⁻¹‖ ≤ r(T_k) = (λ_1 + k)⁻¹` for
all large `k` gives `λ_1 ≤ Re μ` for every eigenvalue `μ`.

## Main statements

* `norm_inv_le_gelfandRadius`: `‖(μ + k)⁻¹‖ ≤ r(T)` for a resolvent eigenpair.
* `le_gelfandRadius_of_sub_mem`: `T x ≥ δ x` with `x ∈ K \ {0}` and `K` normal gives
  `δ ≤ r(T)`.
* `pos_and_inv_le_gelfandRadius`: `x = T(c x)`, `x ∈ K \ {0}` gives `c > 0`, `c⁻¹ ≤ r(T)`.
* `le_re_of_forall_norm_inv_le`: `|μ + k| ≥ λ + k` for all large `k` gives `λ ≤ Re μ`.
* `exists_weak_principal_of_family`.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.3.3, Theorem 3.2.4.
-/

public section

open Filter Topology Set
open scoped Pointwise

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- For a resolvent eigenpair, `‖(μ + k)⁻¹‖ ≤ r(T)` (an eigenvalue of the complexification is
bounded by the spectral radius). -/
theorem norm_inv_le_gelfandRadius {T : X →L[ℝ] X} {k : ℝ} {μ : ℂ} {u v : X}
    (h : IsResolventEigen T k μ u v) : ‖((μ + k : ℂ))⁻¹‖ ≤ gelfandRadius T := by
  obtain ⟨hTu, hTv⟩ := h.apply_eq
  set z : ℂ := ((μ + k : ℂ))⁻¹
  let w : TauCeti.Complexification X := ⟨u, v⟩
  have hw : w ≠ 0 := by
    intro h0
    rcases h.1 with h1 | h1
    · exact h1 (congrArg TauCeti.Complexification.re h0)
    · exact h1 (congrArg TauCeti.Complexification.im h0)
  have hTw : T.complexify w = z • w := by
    refine TauCeti.Complexification.ext ?_ ?_
    · rw [ContinuousLinearMap.complexify_apply_re, TauCeti.Complexification.smul_re]
      exact hTu
    · rw [ContinuousLinearMap.complexify_apply_im, TauCeti.Complexification.smul_im]
      exact hTv
  exact ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hw hTw

/-- **Lower bound for the spectral radius.** If `K` is a normal cone, `T` is positive, and
`T x − δ x ∈ K` for some `x ∈ K \ {0}` and `δ ≥ 0`, then `δ ≤ r(T)`. -/
theorem le_gelfandRadius_of_sub_mem {K : Set X} (hK : IsCone K)
    (hnorm : ∀ x y : X, x ∈ K → y - x ∈ K → ‖x‖ ≤ ‖y‖) {T : X →L[ℝ] X}
    (hT : ∀ x ∈ K, T x ∈ K) {x : X} (hx : x ∈ K) (hx0 : x ≠ 0) {δ : ℝ} (hδ : 0 ≤ δ)
    (hTx : T x - δ • x ∈ K) : δ ≤ gelfandRadius T := by
  have hpow : ∀ n : ℕ, ∀ y ∈ K, (T ^ n) y ∈ K := by
    intro n
    induction n with
    | zero => intro y hy; simpa using hy
    | succ n ih =>
      intro y hy
      rw [pow_succ']
      exact hT _ (ih y hy)
  have hind : ∀ n : ℕ, (T ^ n) x - δ ^ n • x ∈ K := by
    intro n
    induction n with
    | zero => simpa using cone_zero_mem hK
    | succ n ih =>
      have e : (T ^ (n + 1)) x - δ ^ (n + 1) • x =
          (T ^ n) (T x - δ • x) + δ • ((T ^ n) x - δ ^ n • x) := by
        rw [pow_succ, clm_mul_apply]
        rw [map_sub, map_smul, smul_sub, smul_smul, ← pow_succ']
        abel
      rw [e]
      exact cone_add_mem hK (hpow n _ hTx) (cone_smul_mem hK ih hδ)
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hle : ∀ n : ℕ, δ ^ n ≤ ‖T ^ n‖ := by
    intro n
    have h1 := hnorm _ _ (cone_smul_mem hK hx (pow_nonneg hδ n)) (hind n)
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hδ n)] at h1
    have h2 := (h1.trans ((T ^ n).le_opNorm x))
    exact le_of_mul_le_mul_right h2 hxn
  refine ge_of_tendsto (tendsto_gelfandRadius T) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : n ≠ 0 := by omega
  calc δ = (δ ^ n) ^ ((n : ℝ)⁻¹) := (Real.pow_rpow_inv_natCast hδ hn0).symm
    _ ≤ ‖T ^ n‖ ^ ((n : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg hδ n) (hle n) (by positivity)

/-- If `x ∈ K \ {0}` and `x = T (c x)` with `T` positive, `K` a normal cone, then `c > 0` and
`c⁻¹ ≤ r(T)`. -/
theorem pos_and_inv_le_gelfandRadius {K : Set X} (hK : IsCone K)
    (hnorm : ∀ x y : X, x ∈ K → y - x ∈ K → ‖x‖ ≤ ‖y‖) {T : X →L[ℝ] X}
    (hT : ∀ x ∈ K, T x ∈ K) {x : X} (hx : x ∈ K) (hx0 : x ≠ 0) {c : ℝ}
    (hc : x = T (c • x)) : 0 < c ∧ c⁻¹ ≤ gelfandRadius T := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [zero_smul, map_zero] at hc
    exact hx0 hc
  have hTx : T x = c⁻¹ • x := by
    calc T x = c⁻¹ • (c • T x) := by rw [smul_smul, inv_mul_cancel₀ hc0, one_smul]
      _ = c⁻¹ • x := by rw [← map_smul, ← hc]
  have hcpos : 0 < c := by
    by_contra hneg
    push Not at hneg
    have hlt : c < 0 := lt_of_le_of_ne hneg hc0
    have h1 : T x ∈ K := hT x hx
    have h2 : -T x ∈ K := by
      rw [hTx, ← neg_smul]
      exact cone_smul_mem hK hx (by simp [inv_nonpos.2 hlt.le])
    have h3 : T x ∈ K ∩ -K := ⟨h1, by simpa using h2⟩
    rw [hK.2.2, mem_singleton_iff, hTx] at h3
    exact hx0 ((smul_eq_zero.1 h3).resolve_left (inv_ne_zero hc0))
  refine ⟨hcpos, le_gelfandRadius_of_sub_mem hK hnorm hT hx hx0 (inv_nonneg.2 hcpos.le) ?_⟩
  rw [hTx, sub_self]
  exact cone_zero_mem hK

/-- If `‖(μ + k)⁻¹‖ ≤ (λ + k)⁻¹` with `λ + k > 0` for all `k ≥ k₀`, then `λ ≤ Re μ`. -/
theorem le_re_of_forall_norm_inv_le {μ : ℂ} {lam k₀ : ℝ}
    (h : ∀ k ≥ k₀, 0 < lam + k ∧ ‖((μ + k : ℂ))⁻¹‖ ≤ (lam + k)⁻¹) : lam ≤ μ.re := by
  by_contra hlt
  push Not at hlt
  set d := lam - μ.re with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set m := μ.im with hm
  set k := max k₀ (d + m ^ 2 / d + 1 - lam) with hk
  obtain ⟨ht, hle⟩ := h k (le_max_left _ _)
  set t := lam + k with htdef
  have htd : d + m ^ 2 / d + 1 ≤ t := by
    have := le_max_right k₀ (d + m ^ 2 / d + 1 - lam)
    rw [← hk] at this
    rw [htdef]
    linarith
  have hre : ((μ + k : ℂ)).re = t - d := by
    simp only [Complex.add_re, Complex.ofReal_re]
    rw [htdef, hd]
    ring
  have him : ((μ + k : ℂ)).im = m := by simp [hm]
  have hmd : 0 ≤ m ^ 2 / d := div_nonneg (sq_nonneg m) hd0.le
  have hpos : 0 < t - d := by linarith
  have hnorm_pos : 0 < ‖(μ + k : ℂ)‖ := by
    refine norm_pos_iff.2 fun h0 => ?_
    have := congrArg Complex.re h0
    rw [hre, Complex.zero_re] at this
    linarith
  rw [norm_inv, inv_le_inv₀ hnorm_pos ht] at hle
  have hsq : ‖(μ + k : ℂ)‖ ^ 2 = (t - d) ^ 2 + m ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hre, him]
    ring
  have h1 : t ^ 2 ≤ (t - d) ^ 2 + m ^ 2 := by
    rw [← hsq]
    exact pow_le_pow_left₀ ht.le hle 2
  have h2 : m ^ 2 = d * (m ^ 2 / d) := by field_simp
  nlinarith

variable [CompleteSpace X]

/-- **Weak principal eigenvalue from a family of resolvents** (abstract Theorem 3.2.4). Let `K`
be a total normal cone and `T k` (`k ≥ k₀`) compact positive operators with `r(T k) > 0` whose
resolvent eigenpairs `IsResolventEigen (T k) k μ u v` do not depend on `k`. Then there is
`λ₁ ∈ ℝ` with
* `λ₁ + k > 0` and `r(T k) = (λ₁ + k)⁻¹` for every `k ≥ k₀` (independence of the shift);
* a common eigenvector `x ∈ K \ {0}`, `x = T k ((λ₁ + k) x)` for all `k ≥ k₀`;
* `λ₁ ≤ Re μ` for every resolvent eigenvalue `μ`. -/
theorem exists_weak_principal_of_family {K : Set X} (hK : IsTotalCone K)
    (hnorm : ∀ x y : X, x ∈ K → y - x ∈ K → ‖x‖ ≤ ‖y‖) {T : ℝ → X →L[ℝ] X} {k₀ : ℝ}
    (hcpt : ∀ k ≥ k₀, IsCompactOperator (T k)) (hpos : ∀ k ≥ k₀, ∀ x ∈ K, T k x ∈ K)
    (hr : ∀ k ≥ k₀, 0 < gelfandRadius (T k))
    (htrans : ∀ k ≥ k₀, ∀ k' ≥ k₀, ∀ (μ : ℂ) (u v : X),
      IsResolventEigen (T k) k μ u v → IsResolventEigen (T k') k' μ u v) :
    ∃ lam1 : ℝ, (∀ k ≥ k₀, 0 < lam1 + k ∧ gelfandRadius (T k) = (lam1 + k)⁻¹) ∧
      (∃ x ∈ K, x ≠ 0 ∧ ∀ k ≥ k₀, x = T k ((lam1 + k) • x)) ∧
      ∀ k ≥ k₀, ∀ (μ : ℂ) (u v : X), IsResolventEigen (T k) k μ u v → lam1 ≤ μ.re := by
  have hK1 := hK.1
  -- the eigenvector of `T k` for `r(T k)`, as a real resolvent eigenpair
  have hev : ∀ k ≥ k₀, ∃ x ∈ K, x ≠ 0 ∧
      x = T k (((gelfandRadius (T k))⁻¹ - k + k) • x) := by
    intro k hk
    obtain ⟨x, ⟨hxK, hx0⟩, -, -, hTx, -⟩ :=
      lamlou_thm_1_3_3 (hcpt k hk) (by rintro _ ⟨y, hy, rfl⟩; exact hpos k hk y hy) (hr k hk) hK
    refine ⟨x, hxK, hx0, ?_⟩
    rw [sub_add_cancel, map_smul, hTx, smul_smul, inv_mul_cancel₀ (hr k hk).ne', one_smul]
  -- transfer of a real eigenpair to another shift
  have hreal : ∀ k ≥ k₀, ∀ k' ≥ k₀, ∀ (lam : ℝ) (x : X), x ≠ 0 → x = T k ((lam + k) • x) →
      x = T k' ((lam + k') • x) := by
    intro k hk k' hk' lam x hx0 hx
    have h := htrans k hk k' hk' lam x 0 (isResolventEigen_ofReal hx0 hx)
    simpa using h.2.1
  set lamf : ℝ → ℝ := fun k => (gelfandRadius (T k))⁻¹ - k with hlamf
  have hlamk : ∀ k ≥ k₀, lamf k + k = (gelfandRadius (T k))⁻¹ := fun k _ => by
    simp [hlamf]
  -- `λ_{k'} ≤ λ_k`
  have hmono : ∀ k ≥ k₀, ∀ k' ≥ k₀, lamf k' ≤ lamf k := by
    intro k hk k' hk'
    obtain ⟨x, hxK, hx0, hx⟩ := hev k hk
    have hx' := hreal k hk k' hk' _ x hx0 hx
    obtain ⟨hc, hcr⟩ := pos_and_inv_le_gelfandRadius hK1 hnorm (hpos k' hk') hxK hx0 hx'
    have h1 : (gelfandRadius (T k'))⁻¹ ≤ lamf k + k' := by
      have := (inv_le_inv₀ (hr k' hk') (inv_pos.2 hc)).2 hcr
      rwa [inv_inv] at this
    rw [← hlamk k' hk'] at h1
    linarith
  set lam1 := lamf k₀ with hlam1
  have heq : ∀ k ≥ k₀, lamf k = lam1 := fun k hk =>
    le_antisymm (hmono k₀ le_rfl k hk) (hmono k hk k₀ le_rfl)
  have hrk : ∀ k ≥ k₀, 0 < lam1 + k ∧ gelfandRadius (T k) = (lam1 + k)⁻¹ := by
    intro k hk
    have h := hlamk k hk
    rw [heq k hk] at h
    refine ⟨h ▸ inv_pos.2 (hr k hk), ?_⟩
    rw [h, inv_inv]
  refine ⟨lam1, hrk, ?_, ?_⟩
  · obtain ⟨x, hxK, hx0, hx⟩ := hev k₀ le_rfl
    refine ⟨x, hxK, hx0, fun k hk => hreal k₀ le_rfl k hk _ x hx0 ?_⟩
    simpa [hlam1, hlamf] using hx
  · intro k hk μ u v h
    refine le_re_of_forall_norm_inv_le (k₀ := k₀) fun k' hk' => ⟨(hrk k' hk').1, ?_⟩
    rw [← (hrk k' hk').2]
    exact norm_inv_le_gelfandRadius (htrans k hk k' hk' μ u v h)

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
