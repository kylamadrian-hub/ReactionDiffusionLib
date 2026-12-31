/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompSrc
public import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.StrongPos

/-!
# Strong positivity for the competition system (internal)

Lam–Lou §2.3, system (2.35), first part. A source solution whose source is
`κ u` is a solution of the homogeneous class with zero-order coefficient `κ`
(`IsSrcSol.isEvolSol_of_lin`). Each component of a solution of the competition system has the
source `κ_k u_k`, `κ_k = σ_k (m − u_0 − u_1)`, which is bounded and continuous on `Ω × (0, T)`,
so the strong positivity of class solutions (`Ch02Evol.IsEvolSol.pos`, via
`huska_lem_3_2_pos`) gives `IsCompSol.pos`: `u_k(·, 0) ≥ 0`, `u_k(·, 0) ≢ 0` ⇒ `u_k > 0` on
`Ω̄ × (0, T]`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsSrcSol.isEvolSol_of_lin`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.IsCompSol.pos`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}

/-- A source solution with source `κ u` is a class solution with zero-order coefficient `κ`. -/
theorem IsSrcSol.isEvolSol_of_lin
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {s t : ℝ}
    {F u κ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsSrcSol Ω a b p (fun _ => 0) p0 s t F u)
    (hF : ∀ X ∈ Ω ×ˢ Ioo s t, F X = κ X * u X) : IsEvolSol Ω a b p κ p0 s t u := by
  refine ⟨hu.cont, fun Q' h1 h2 h3 => ?_, hu.grad⟩
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu.strong Q' h1 h2 h3
  refine ⟨ut, ux, uxx, hW, ?_⟩
  filter_upwards [heq, ae_restrict_mem h1.measurableSet] with X hX hXQ
  rw [hF X (h3 (subset_closure hXQ))] at hX
  simp only [zero_mul, sub_zero] at hX
  linarith

/-- **Strong positivity for the competition system.** See the module docstring. -/
theorem IsCompSol.pos (hΩ : IsSmoothConnectedDomain Ω)
    {a : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0 : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {σ : Fin 2 → ℝ}
    {m : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {T lam0 Λ κ B : ℝ} (hT : 0 < T) (hlam0 : 0 < lam0)
    (hκ : 0 < κ) (ω : ℝ → ℝ) (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) (k : Fin 2)
    (hell : ∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
      lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a k X i j * ξ i * ξ j)
    (hbd : ∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |a k X i j| ≤ Λ) ∧ ‖b k X‖ ≤ Λ)
    (ham : ∀ i j, AEStronglyMeasurable (fun X => a k X i j) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hbm : ∀ i, AEStronglyMeasurable (fun X => b k X i) (volume.restrict (Ω ×ˢ Ioo 0 T)))
    (hobl : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
      κ * ‖p k X‖ ≤ inner ℝ (p k X) (-inwardUnitNormal Ω X.1) ∧ κ ≤ ‖p k X‖ ∧
        0 ≤ p0 k X ∧ p0 k X ≤ Λ * inner ℝ (p k X) (-inwardUnitNormal Ω X.1))
    (hmod : ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
      ‖p k X - p k Y‖ ≤ ω (dist X Y) ∧ |p0 k X - p0 k Y| ≤ ω (dist X Y))
    (hm : ContinuousOn m (closure Ω ×ˢ Icc 0 T))
    {u : Fin 2 → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu : IsCompSol Ω a b p p0 σ m 0 T u)
    (hB : ∀ X ∈ Ω ×ˢ Ioo 0 T, |m X| ≤ B ∧ ∀ l, |u l X| ≤ B) (hΛ : |σ k| * (3 * |B|) ≤ Λ)
    (h0 : ∀ x ∈ closure Ω, 0 ≤ u k (x, 0)) (h0ne : ∃ x ∈ closure Ω, u k (x, 0) ≠ 0) :
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u k (x, t) := by
  set c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ := fun X => σ k * (m X - u 0 X - u 1 X) with hc
  have hev : IsEvolSol Ω (a k) (b k) (p k) c (p0 k) 0 T (u k) :=
    IsSrcSol.isEvolSol_of_lin (hu k) fun X _ => by simp only [compSrc, hc]; ring
  have hsub : Ω ×ˢ Ioo (0 : ℝ) T ⊆ closure Ω ×ˢ Icc 0 T :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hcc : ContinuousOn c (Ω ×ˢ Ioo 0 T) :=
    (continuousOn_const.mul ((hm.sub (hu 0).cont).sub (hu 1).cont)).mono hsub
  have hcm : AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)) :=
    hcc.aestronglyMeasurable (hΩ.isOpen.measurableSet.prod measurableSet_Ioo)
  refine hev.pos hΩ hT hlam0 hκ ω hω hell (fun X hX => ⟨(hbd X hX).1, (hbd X hX).2, ?_⟩) ham
    hbm hcm hobl hmod h0 h0ne
  obtain ⟨h1, h2⟩ := hB X hX
  refine le_trans ?_ hΛ
  simp only [hc]
  rw [abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have := h2 0
  have := h2 1
  have hB' := le_abs_self B
  rw [abs_le] at *
  constructor <;> linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
