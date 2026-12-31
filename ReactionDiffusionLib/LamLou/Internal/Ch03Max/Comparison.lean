/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicObliqueSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenBoundarySupersolution
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.Operator
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.Telescope
import ReactionDiffusionLib.LamLou.Internal.Ch03Max.WeakMaxMain

/-!
# Comparison principle for cooperative parabolic systems (internal)

Lam–Lou, Theorem 3.1.5 (p. 61). For a generalized subsolution `(u_k)` and a generalized
supersolution `(v_k)` of `(u_k)_t + L_k u_k = f_k(x, t, u)`, `B_k u_k = g_k`, with `u_k(·, 0) ≤
v_k(·, 0)` and `f_k` nondecreasing in `u_ℓ` (`ℓ ≠ k`), `w_k = u_k − v_k` satisfies
`(w_k)_t + L_k w_k ≤ ∑_ℓ c_{kℓ} w_ℓ`, `B_k w_k ≤ 0` in the generalized sense (the difference of
the touching functions touches `w_k` from below), with `c_{kℓ}` the telescoping difference
quotients of `Telescope.lean`: `c_{kℓ} ≥ 0` for `k ≠ ℓ`, and `|c_{kℓ}|` is bounded by the maximum
of `‖D_u f_k‖` over `Ω̄_T × {|z| ≤ R}`, `R` a bound of `u`, `v`. The weak maximum principle with
bounded coefficients (`weak_max_of_bdd`) gives `w_k ≤ 0`.

## Main statements

* `comparison`: Theorem 3.1.5.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, §3.1,
  pp. 61–62.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Max

open Set Filter Topology Metric ReactionDiffusionLib.LamLou TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen

variable {N K : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

theorem le_sum_abs {ι : Type*} [Fintype ι] (B : ι → ℝ) (i : ι) : B i ≤ ∑ j, |B j| :=
  (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |B j|) (fun j _ => abs_nonneg (B j)) (Finset.mem_univ i))

/-- **Lam–Lou, Theorem 3.1.5** (internal). -/
theorem comparison {Ω : Set E} {T : ℝ} {a : Fin K → E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin K → E × ℝ → E} {p0 : Fin K → E × ℝ → ℝ}
    (hset : ∀ k, IsParabolicObliqueSetting Ω T (a k) (b k) (fun _ => 0) (p k) (p0 k))
    {f : Fin K → E × ℝ → (Fin K → ℝ) → ℝ}
    (hf_diff : ∀ k, ∀ X ∈ closure Ω ×ˢ Icc 0 T, Differentiable ℝ (f k X))
    (hf_C1 : ∀ k, ContinuousOn
      (fun z : (E × ℝ) × (Fin K → ℝ) => fderiv ℝ (f k z.1) z.2)
      ((closure Ω ×ˢ Icc 0 T) ×ˢ univ))
    (hf_coop : ∀ k l, l ≠ k → ∀ X ∈ Ω ×ˢ Ioc 0 T, ∀ w : Fin K → ℝ,
      Monotone (fun s => f k X (Function.update w l s)))
    {g : Fin K → E × ℝ → ℝ} {u0 : Fin K → E → ℝ} {u v : Fin K → E × ℝ → ℝ}
    (hu_cont : ∀ k, ContinuousOn (u k) (closure Ω ×ˢ Icc 0 T))
    (hv_cont : ∀ k, ContinuousOn (v k) (closure Ω ×ˢ Icc 0 T))
    (hu : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => f k X (fun l => u l X)) (u k))
    (huB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (g k) (u k))
    (hv : ∀ k, IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => f k X (fun l => v l X)) (v k))
    (hvB : ∀ k, IsParabolicGenBoundarySupersolution (frontier Ω ×ˢ Ioc 0 T)
      (closure Ω ×ˢ Icc 0 T) (p k) (p0 k) (g k) (v k))
    (hu0 : ∀ k, ∀ x ∈ Ω, u k (x, 0) ≤ u0 k x) (hv0 : ∀ k, ∀ x ∈ Ω, u0 k x ≤ v k (x, 0)) :
    ∀ k, ∀ X ∈ Ω ×ˢ Ioc 0 T, u k X ≤ v k X := by
  intro k₀ X hX
  obtain ⟨⟨hΩsc, -⟩, -⟩ := hset k₀
  rw [isSmoothConnectedDomain_def] at hΩsc
  obtain ⟨-, hΩb, -⟩ := isSmoothBoundedDomain_iff.1 hΩsc.1
  set Kc := closure Ω ×ˢ Icc 0 T with hKc
  have hKcc : IsCompact Kc :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hΩb.closure).prod isCompact_Icc
  -- a common bound `R` of `u` and `v`
  have hbd : ∀ (w : Fin K → E × ℝ → ℝ), (∀ k, ContinuousOn (w k) Kc) →
      ∀ i, ∃ R : ℝ, ∀ X ∈ Kc, |w i X| ≤ R := fun w hw i => by
    obtain ⟨R, hR⟩ := hKcc.exists_bound_of_continuousOn (hw i)
    exact ⟨R, fun X hX => by simpa using hR X hX⟩
  choose Ru hRu using hbd u hu_cont
  choose Rv hRv using hbd v hv_cont
  set R := ∑ i, |Ru i| + ∑ i, |Rv i| with hRdef
  have hR0 : 0 ≤ R := add_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  have hRu' : ∀ X ∈ Kc, ∀ i, |u i X| ≤ R := fun X hX i =>
    ((hRu i X hX).trans (le_sum_abs Ru i)).trans
      (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  have hRv' : ∀ X ∈ Kc, ∀ i, |v i X| ≤ R := fun X hX i =>
    ((hRv i X hX).trans (le_sum_abs Rv i)).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  -- a bound `B` of `D_u f_k` on `Ω̄_T × {‖z‖ ≤ R}`
  have hbdf : ∀ k, ∃ B : ℝ, ∀ X ∈ Kc, ∀ z ∈ closedBall (0 : Fin K → ℝ) R,
      ‖fderiv ℝ (f k X) z‖ ≤ B := fun k => by
    have hc := hKcc.prod (isCompact_closedBall (0 : Fin K → ℝ) R)
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuousOn
      ((hf_C1 k).mono (prod_mono subset_rfl (subset_univ _)))
    exact ⟨B, fun X hX z hz => hB (X, z) ⟨hX, hz⟩⟩
  choose Bf hBf using hbdf
  set B := ∑ k, |Bf k| with hBdef
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => abs_nonneg _
  -- the coefficients and the difference
  set Cc : E × ℝ → Matrix (Fin K) (Fin K) ℝ :=
    fun X k l => telCoeff (f k X) (fun i => u i X) (fun i => v i X) l with hCc
  set w : Fin K → E × ℝ → ℝ := fun k X => u k X - v k X with hw
  have hsub : Ω ×ˢ Ioc 0 T ⊆ Kc := prod_mono subset_closure Ioc_subset_Icc_self
  have hCb : ∀ k l, ∀ X ∈ Ω ×ˢ Ioc 0 T, |Cc X k l| ≤ B := by
    intro k l X hX
    exact abs_telCoeff_le (f k X) hR0 hB0 (hRu' X (hsub hX)) (hRv' X (hsub hX))
      (fun z _ => hf_diff k X (hsub hX) z)
      (fun z hz => (hBf k X (hsub hX) z hz).trans (le_sum_abs Bf k)) l
  have hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioc 0 T, 0 ≤ Cc X k l := by
    intro k l hkl X hX
    exact telCoeff_nonneg _ _ _ l (hf_coop k l (Ne.symm hkl) X hX _)
  have hw_cont : ∀ k, ContinuousOn (w k) Kc := fun k => (hu_cont k).sub (hv_cont k)
  have hw0 : ∀ k, ∀ x ∈ Ω, w k (x, 0) ≤ 0 := fun k x hx =>
    sub_nonpos.2 ((hu0 k x hx).trans (hv0 k x hx))
  have hwI : ∀ k, IsParabolicGenSubsolution (Ω ×ˢ Ioc 0 T) (a k) (b k) (fun _ => 0)
      (fun X _ _ => ∑ l, Cc X k l * w l X) (w k) := by
    intro k X₀ hX₀
    obtain ⟨Vu, hXu, θu, hθu, hleu, hequ, hinu⟩ := hu k X₀ hX₀
    obtain ⟨Vv, hXv, θv, hθv, hlev, heqv, hinv⟩ := hv k X₀ hX₀
    have hθu' : IsC21On (Vu ∩ Vv) θu := IsC21On.inter hθu (IsC21On.isOpen hθv)
    have hθv' : IsC21On (Vu ∩ Vv) θv := IsC21On.mono hθv
      ((IsC21On.isOpen hθu).inter (IsC21On.isOpen hθv)) inter_subset_right
    have hX' : X₀ ∈ Vu ∩ Vv := ⟨hXu, hXv⟩
    refine ⟨Vu ∩ Vv, hX', fun X => θu X - θv X, IsC21On.sub hθu' hθv',
      fun X hX => sub_le_sub (hleu X ⟨hX.1.1, hX.2⟩) (hlev X ⟨hX.1.2, hX.2⟩),
      by simp only [hequ, heqv, hw], ?_⟩
    rw [parabolicOp_sub hθu' hθv' hX']
    simp only at hinu hinv ⊢
    have htel : f k X₀ (fun i => u i X₀) - f k X₀ (fun i => v i X₀) =
        ∑ l, Cc X₀ k l * w l X₀ := sub_eq_sum_telCoeff _ _ _
    linarith
  have hwB : ∀ k, IsParabolicGenBoundarySubsolution (frontier Ω ×ˢ Ioc 0 T) Kc (p k) (p0 k)
      (fun _ => 0) (w k) := by
    intro k X₀ hX₀
    obtain ⟨Vu, hXu, θu, hθu, hleu, hequ, hinu⟩ := huB k X₀ hX₀
    obtain ⟨Vv, hXv, θv, hθv, hlev, heqv, hinv⟩ := hvB k X₀ hX₀
    have hθu' : IsC21On (Vu ∩ Vv) θu := IsC21On.inter hθu (IsC21On.isOpen hθv)
    have hθv' : IsC21On (Vu ∩ Vv) θv := IsC21On.mono hθv
      ((IsC21On.isOpen hθu).inter (IsC21On.isOpen hθv)) inter_subset_right
    have hX' : X₀ ∈ Vu ∩ Vv := ⟨hXu, hXv⟩
    refine ⟨Vu ∩ Vv, hX', fun X => θu X - θv X, IsC21On.sub hθu' hθv',
      fun X hX => sub_le_sub (hleu X ⟨hX.1.1, hX.2⟩) (hlev X ⟨hX.1.2, hX.2⟩),
      by simp only [hequ, heqv, hw], ?_⟩
    simp only
    rw [fderiv_fun_sub (IsC21On.differentiableAt_slice hθu' hX')
      (IsC21On.differentiableAt_slice hθv' hX'), sub_apply]
    linarith
  exact sub_nonpos.1 (weak_max_of_bdd hset hCb hcoop hw_cont hw0 hwI hwB k₀ X hX)

end ReactionDiffusionLib.LamLou.Internal.Ch03Max
