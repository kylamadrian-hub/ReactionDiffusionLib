/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompCompare
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.TimeMul
import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.Compare

/-!
# Strong competitive monotonicity for (2.35) (internal)

Lam–Lou §2.3, second part. `IsSrcSol.timeMul`: `m(t) u` is a source solution
with source `m F + m' u` (`m` smooth). `IsSrcSol.pos_of_ge`: let `w` be a source solution on
`[0, T]` (zero-order coefficient `0`) with source `F ≥ −ρ w` (`ρ ≥ 0`), `w(·, 0) ≥ 0`,
`w(·, 0) ≢ 0`, and let `h` be a homogeneous class solution with `h(·, 0) = w(·, 0)` (e.g. from a
lift). Then `w ≥ e^{−ρ t} h > 0` on `Ω̄ × (0, T]`: `d = w − e^{−ρ t} h` has source
`F + ρ e^{−ρ t} h ≥ −ρ d` and `d(·, 0) = 0`, so `d ≥ 0` (`IsSrcSol.ge_of_lin`), and `h > 0` by
Hüska's positivity (`Ch02Evol.IsEvolSol.pos`).

Applied to the competitive difference `(u_0 − u'_0, u'_1 − u_1)` (source
`C_{00} w_0 + C_{01} w_1 ≥ −|C_{00}| w_0` once `w ≥ 0`, `IsCompSol.compete`):
`IsCompSol.compete_strong` gives `u'_0 < u_0` (resp. `u_1 < u'_1`) on `Ω̄ × (0, T]` when the data
are ordered and differ in that component.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsSrcSol.timeMul`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsSrcSol.pos_of_ge`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.compete_strong`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped RealInnerProductSpace ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- **Time factor in the source class**: `m(t) u` has source `m F + m' u`. -/
theorem IsSrcSol.timeMul
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ} {m : ℝ → ℝ} (hm : ContDiff ℝ ∞ m)
    {F u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p c p0 s t F u) :
    IsSrcSol Ω a b p c p0 s t (fun X => m X.2 * F X + deriv m X.2 * u X)
      (fun X => m X.2 * u X) := by
  obtain ⟨Du, hDc, hDd, hBc⟩ := hu.grad
  have hmc : Continuous m := hm.continuous
  refine ⟨(hmc.comp continuous_snd).continuousOn.mul hu.cont, fun Q' h1 h2 h3 => ?_,
    ⟨fun X => m X.2 • Du X, ((hmc.comp continuous_snd).continuousOn).smul hDc,
      fun X hX => (hDd X hX).const_smul (m X.2), fun X hX => ?_⟩⟩
  · refine Ch02Eig.strongSol_timeMul (t₁ := s) (t₂ := t) (fun X hX => ?_) hm
      (hu.strong Q' h1 h2 h3)
    have := h3 (subset_closure hX)
    exact ⟨mem_univ _, Ioo_subset_Icc_self this.2⟩
  · have h := hBc X hX
    change m X.2 * Du X (p X) + p0 X * (m X.2 * u X) = 0
    linear_combination m X.2 * h

/-- **Strong positivity with a lower bound on the source.** See the module docstring. -/
theorem IsSrcSol.pos_of_ge (hΩ : IsSmoothConnectedDomain Ω)
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {lam Λ' T lam0 Λ κ ρ : ℝ}
    (hH : EvolHyp Ω lam Λ' 0 a b p (fun _ => 0) p0) (hT : 0 < T) (hlam0 : 0 < lam0)
    (hκ : 0 < κ) (ωm : ℝ → ℝ) (hω : Tendsto ωm (𝓝[>] 0) (𝓝 0))
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |(0 : ℝ)| ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p X‖ ≤ inner ℝ (p X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p X‖ ∧
        0 ≤ p0 X ∧ p0 X ≤ Λ * inner ℝ (p X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p X - p Y‖ ≤ ωm (dist X Y) ∧ |p0 X - p0 Y| ≤ ωm (dist X Y))
    {F w h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hw : IsSrcSol Ω a b p (fun _ => 0) p0 0 T F w)
    (hh : IsEvolSol Ω a b p (fun _ => 0) p0 0 T h) (hρ : 0 ≤ ρ)
    (hF : ∀ X ∈ Ω ×ˢ Ioo 0 T, -ρ * w X ≤ F X)
    (hwh : ∀ x ∈ closure Ω, h (x, 0) = w (x, 0)) (h0 : ∀ x ∈ closure Ω, 0 ≤ w (x, 0))
    (h0ne : ∃ x ∈ closure Ω, w (x, 0) ≠ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < w (x, t) := by
  set e : ℝ → ℝ := fun s => Real.exp (-ρ * s) with he
  have hec : ContDiff ℝ ∞ e :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun s : ℝ => -ρ * s)
  have hde : ∀ s, deriv e s = -ρ * e s := fun s => by
    have := ((hasDerivAt_id s).const_mul (-ρ)).exp
    simp only [he, id, mul_one] at this ⊢
    rw [this.deriv]; ring
  have hH' := IsSrcSol.timeMul hec (Ch03Per.IsEvolSol.isSrcSol hh)
  have hd := hw.sub hH'
  have hdge := IsSrcSol.ge_of_lin hH hd (κ := fun _ => -ρ) (M := ρ) (r := 0)
    (fun X _ => by rw [abs_neg, abs_of_nonneg hρ]) (fun X hX => ?_) le_rfl (fun x hx => by
      simp only [he, mul_zero, Real.exp_zero, one_mul, hwh x hx, sub_self, le_refl])
  · intro x hx t ht
    have h1 := hdge x hx t (Ioc_subset_Icc_self ht)
    have h2 := hh.pos hΩ hT hlam0 hκ ωm hω hell hbd ham hbm aestronglyMeasurable_const hobl hmod
      (fun y hy => by rw [hwh y hy]; exact h0 y hy)
      (by obtain ⟨y, hy, hne⟩ := h0ne; exact ⟨y, hy, by rw [hwh y hy]; exact hne⟩) x hx t ht
    have h3 : 0 < e t * h (x, t) := mul_pos (Real.exp_pos _) h2
    simp only at h1
    linarith
  · have h1 := hF X hX
    simp only [mul_zero, zero_add, hde]
    nlinarith

/-- **Strong competitive monotonicity.** For solutions on `[0, T]` with ordered data
`u'_0 ≤ u_0`, `u_1 ≤ u'_1` at time `0`, nonnegative and bounded by `B`, if the data differ in
component `j` and `hh` is a homogeneous solution with the data of the competitive difference in
that component, then the strict inequality holds in component `j` on `Ω̄ × (0, T]`. -/
theorem IsCompSol.compete_strong (hΩ : IsSmoothConnectedDomain Ω)
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {lam Λ' T lam0 Λ κ B : ℝ}
    (hH : ∀ k, EvolHyp Ω lam Λ' 0 (a k) (b k) (p k) (fun _ => 0) (p0 k)) (hT : 0 < T)
    (hlam0 : 0 < lam0) (hκ : 0 < κ) (ωm : ℝ → ℝ) (hω : Tendsto ωm (𝓝[>] 0) (𝓝 0)) (j : Fin 2)
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ l, a j X i l * ξ i * ξ l)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i l, |a j X i l| ≤ Λ) ∧ ‖b j X‖ ≤ Λ ∧ |(0 : ℝ)| ≤ Λ)
    (ham : ∀ i l, AEStronglyMeasurable (fun X => a j X i l) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b j X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p j X‖ ≤ inner ℝ (p j X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p j X‖ ∧
        0 ≤ p0 j X ∧ p0 j X ≤ Λ * inner ℝ (p j X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p j X - p j Y‖ ≤ ωm (dist X Y) ∧ |p0 j X - p0 j Y| ≤ ωm (dist X Y))
    {u u' : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu : IsCompSol Ω a b p p0 σ m 0 T u) (hu' : IsCompSol Ω a b p p0 σ m 0 T u')
    (hσ : ∀ k, 0 ≤ σ k) (hB : ∀ X ∈ Ω ×ˢ Ioo 0 T,
      |m X| ≤ B ∧ (∀ k, |u k X| ≤ B) ∧ ∀ k, |u' k X| ≤ B)
    (hpos : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ k, 0 ≤ u k X ∧ 0 ≤ u' k X)
    (h0 : ∀ x ∈ closure Ω, u' 0 (x, 0) ≤ u 0 (x, 0) ∧ u 1 (x, 0) ≤ u' 1 (x, 0))
    {h : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hh : IsEvolSol Ω (a j) (b j) (p j) (fun _ => 0)
      (p0 j) 0 T h)
    (hwh : ∀ x ∈ closure Ω, h (x, 0) = compDiff u u' j (x, 0))
    (h0ne : ∃ x ∈ closure Ω, compDiff u u' j (x, 0) ≠ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < compDiff u u' j (x, t) := by
  have hcomp := compete hH hu hu' hσ hB (fun X hX => ⟨(hpos X hX 0).2, (hpos X hX 1).1⟩) h0
  have hsys := diff_isSysSol hu hu'
  set ρ : ℝ := (|σ 0| + |σ 1|) * (4 * |B|) with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  have hw0 : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ k, 0 ≤ compDiff u u' k X := by
    intro X hX k
    have hXc : X ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    obtain ⟨h1, h2⟩ := hcomp X.1 hXc.1 X.2 hXc.2
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    · simp only [compDiff, Matrix.cons_val_zero]; linarith
    · simp only [compDiff, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith
  have hcoop : ∀ k l, k ≠ l → ∀ X ∈ Ω ×ˢ Ioo 0 T, 0 ≤ compMat σ m u u' X k l := by
    intro k l hkl X hX
    obtain rfl | rfl : k = 0 ∨ k = 1 := by fin_cases k <;> simp
    all_goals obtain rfl | rfl : l = 0 ∨ l = 1 := by fin_cases l <;> simp
    all_goals simp only [ne_eq, not_true_eq_false] at hkl
    all_goals simp only [compMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one]
    · exact mul_nonneg (hσ 0) (hpos X hX 0).2
    · exact mul_nonneg (hσ 1) (hpos X hX 1).1
  refine IsSrcSol.pos_of_ge hΩ (hH j) hT hlam0 hκ ωm hω hell hbd ham hbm hobl hmod (hsys j) hh
    hρ0 (fun X hX => ?_) hwh (fun x hx => ?_) h0ne
  · have hjj : |compMat σ m u u' X j j| ≤ ρ := by
      obtain ⟨h1, h2, h3⟩ := hB X hX
      exact abs_compMat_le (h1.trans (le_abs_self B)) (fun k => (h2 k).trans (le_abs_self B))
        (fun k => (h3 k).trans (le_abs_self B)) j j
    have hsplit : ∑ l, compMat σ m u u' X j l * compDiff u u' l X =
        compMat σ m u u' X j j * compDiff u u' j X +
          ∑ l ∈ Finset.univ.erase j, compMat σ m u u' X j l * compDiff u u' l X :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ j)).symm
    have hrest : 0 ≤ ∑ l ∈ Finset.univ.erase j, compMat σ m u u' X j l * compDiff u u' l X :=
      Finset.sum_nonneg fun l hl => mul_nonneg (hcoop j l (Finset.ne_of_mem_erase hl).symm X hX)
        (hw0 X hX l)
    have hwj := hw0 X hX j
    have h1 : -ρ * compDiff u u' j X ≤ compMat σ m u u' X j j * compDiff u u' j X := by
      have := neg_abs_le (compMat σ m u u' X j j)
      nlinarith
    rw [hsplit]
    linarith
  · obtain ⟨h1, h2⟩ := h0 x hx
    obtain rfl | rfl : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    · simp only [compDiff, Matrix.cons_val_zero]; linarith
    · simp only [compDiff, Matrix.cons_val_one, Matrix.cons_val_fin_one]; linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
