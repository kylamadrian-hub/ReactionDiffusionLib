/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompSrc
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.Compare

/-!
# Existence for the competition system (2.35) (internal)

Lam–Lou §2.3. `exists_isCompSol`: let `m` be continuous on `Ω̄ × [0, T]`,
`σ_k ≥ 0`, and `R ≥ 0` with `m ≤ R`. Given homogeneous solutions `h_k` (the data) with
`0 ≤ h_k(·, 0) ≤ R` and a solver for the scalar zero-initial problems, there is a solution `u`
of the competition system in the source class with `u(·, 0) = h(·, 0)` and `0 ≤ u_k ≤ R` on
`Ω̄ × [0, T]`.

Proof: Picard iteration (`exists_lipSysSol`) for the source truncated to `[0, R]`
(`compSrcClip`, globally Lipschitz), then removal of the truncation. Writing
`f(x) = compSrcClip(…, w_k := x)`, the source of `u_k` is `f(u_k)`; `f(0) = 0` and `f(R) ≤ 0`,
so with the difference quotients `κ = (f(u_k) − f(0))/u_k` and `κ' = (f(u_k) − f(R))/(u_k − R)`
(bounded by the Lipschitz constant) the comparisons `IsSrcSol.ge_of_lin` and
`IsSrcSol.le_of_lin` give `0 ≤ u_k ≤ R`, where truncation is inactive.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.clipSol_bounds`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.exists_isCompSol`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter Function
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {σ : Fin 2 → ℝ}
  {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Bounds for solutions of the truncated system**: `0 ≤ u_k ≤ R` on `Ω̄ × [s, t]`. -/
theorem clipSol_bounds {s t lam Λ R M : ℝ} (hR : 0 ≤ R) (hσ : ∀ k, 0 ≤ σ k)
    (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    (hmM : ∀ X ∈ Ω ×ˢ Ioo s t, |m X| ≤ M) (hmR : ∀ X ∈ Ω ×ˢ Ioo s t, m X ≤ R)
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsLipSysSol Ω a b p p0 (compSrcClip R σ m) s t u)
    (h0 : ∀ k, ∀ x ∈ closure Ω, 0 ≤ u k (x, s) ∧ u k (x, s) ≤ R) :
    ∀ k, ∀ x ∈ closure Ω, ∀ t' ∈ Icc s t, 0 ≤ u k (x, t') ∧ u k (x, t') ≤ R := by
  intro k
  set f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → ℝ :=
    fun X x => compSrcClip R σ m k X (update (fun l => u l X) k x) with hf
  have hF : ∀ X, compSrcClip R σ m k X (fun l => u l X) = f X (u k X) := by
    intro X
    simp only [hf]
    congr 1
    exact (update_eq_self k _).symm
  set L : ℝ := |σ k| * (M + 4 * R) with hL
  have hlip : ∀ X ∈ Ω ×ˢ Ioo s t, ∀ x y, |f X x - f X y| ≤ L * |x - y| :=
    fun X hX x y => compSrcClip_update_lip hR k (hmM X hX) _ x y
  have hL0 : ∀ X ∈ Ω ×ˢ Ioo s t, 0 ≤ L := by
    intro X hX
    have := (abs_nonneg _).trans (hmM X hX)
    positivity
  have hsol := hu k
  intro x hx t' ht'
  by_cases hne : (Ω ×ˢ Ioo s t).Nonempty
  swap
  · -- degenerate cylinder: `t' = s` or `Ω = ∅`
    rcases ht'.1.eq_or_lt with h | h
    · subst h; exact h0 k x hx
    · exfalso
      have hΩe : Ω = ∅ := by
        by_contra hΩ
        obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.2 hΩ
        exact hne ⟨(y, (s + t') / 2), hy, by constructor <;> linarith [ht'.2]⟩
      rw [hΩe, closure_empty] at hx
      exact hx
  obtain ⟨X₀, hX₀⟩ := hne
  have hL00 := hL0 X₀ hX₀
  constructor
  · refine IsSrcSol.ge_of_lin (hH k) hsol (κ := fun X => dq (f X) (u k X) 0) (M := L)
      (fun X hX => abs_dq_le hL00 (hlip X hX _ _)) (fun X hX => ?_) le_rfl
      (fun y hy => (h0 k y hy).1) x hx t' ht'
    have e := dq_mul (f X) (u k X) 0
    have hf0 : f X 0 = 0 := compSrcClip_update_zero hR σ m k X _
    simp only [hF X]
    linarith
  · refine IsSrcSol.le_of_lin (hH k) hsol (κ := fun X => dq (f X) (u k X) R) (M := L)
      (fun X hX => abs_dq_le hL00 (hlip X hX _ _)) (fun X hX => ?_) hR
      (fun y hy => (h0 k y hy).2) x hx t' ht'
    have e := dq_mul (f X) (u k X) R
    have hfR : f X R ≤ 0 := compSrcClip_update_R_nonpos hR k (hσ k) (hmR X hX) _
    simp only [hF X]
    linarith

/-- **Existence for the competition system.** See the module docstring. -/
theorem exists_isCompSol {T lam Λ R : ℝ} (hT : 0 ≤ T) (hR : 0 ≤ R) (hσ : ∀ k, 0 ≤ σ k)
    (hH : ∀ k, EvolHyp Ω lam Λ 0 (a k) (b k) (p k) (fun _ => 0) (p0 k))
    (hm : ContinuousOn m (closure Ω ×ˢ Icc 0 T))
    (hmR : ∀ X ∈ closure Ω ×ˢ Icc 0 T, m X ≤ R)
    (hZ : ∀ k (F : EuclideanSpace ℝ (Fin N) × ℝ → ℝ), ContinuousOn F (closure Ω ×ˢ Icc 0 T) →
      ∃ z, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T F z ∧
        ∀ x ∈ closure Ω, z (x, 0) = 0)
    {h : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hh : ∀ k, IsSrcSol Ω (a k) (b k) (p k) (fun _ => 0) (p0 k) 0 T (fun _ => 0) (h k))
    (h0 : ∀ k, ∀ x ∈ closure Ω, 0 ≤ h k (x, 0) ∧ h k (x, 0) ≤ R) :
    ∃ u, IsCompSol Ω a b p p0 σ m 0 T u ∧ (∀ k, ∀ x ∈ closure Ω, u k (x, 0) = h k (x, 0)) ∧
      ∀ k, ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ u k X ∧ u k X ≤ R := by
  set S := closure Ω ×ˢ Icc (0 : ℝ) T with hS
  have hSc : IsCompact S := (hH 0).hΩ.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hSc.exists_bound_of_continuousOn hm
  set M : ℝ := |C| with hM
  have hmM : ∀ X ∈ S, |m X| ≤ M := fun X hX => by
    have := hC X hX
    rw [Real.norm_eq_abs] at this
    exact this.trans (le_abs_self C)
  have hM0 : 0 ≤ M := abs_nonneg C
  set L : ℝ := (|σ 0| + |σ 1|) * (M + 4 * R) with hL
  have hL0 : 0 ≤ L := by positivity
  have hGL : ∀ k, ∀ X ∈ S, ∀ (w w' : Fin 2 → ℝ) (V : ℝ), (∀ l, |w l - w' l| ≤ V) →
      |compSrcClip R σ m k X w - compSrcClip R σ m k X w'| ≤ L * V := by
    intro k X hX w w' V hV
    have hV0 : 0 ≤ V := (abs_nonneg _).trans (hV 0)
    refine (compSrcClip_lip hR k (hmM X hX) w w' V hV).trans ?_
    have hσk : |σ k| ≤ |σ 0| + |σ 1| := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
      · linarith [abs_nonneg (σ 1)]
      · linarith [abs_nonneg (σ 0)]
    have hMR : 0 ≤ M + 4 * R := by positivity
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hσk hMR) hV0
    linarith
  obtain ⟨u, hu, hu0⟩ := exists_lipSysSol hT hL0 hH
    (fun k => continuousOn_compSrcClip R σ hm k) hGL hZ hh
  have hmemS : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) T, X ∈ S := fun X hX =>
    ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
  have hb := clipSol_bounds hR hσ hH (fun X hX => hmM X (hmemS X hX))
    (fun X hX => hmR X (hmemS X hX)) hu (fun k x hx => by rw [hu0 k x hx]; exact h0 k x hx)
  have hbS : ∀ k, ∀ X ∈ S, 0 ≤ u k X ∧ u k X ≤ R := fun k X hX => hb k X.1 hX.1 X.2 hX.2
  refine ⟨u, fun k => (hu k).congr_src fun X hX => ?_, hu0, hbS⟩
  exact compSrcClip_eq fun l => hbS l X (hmemS X hX)

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
