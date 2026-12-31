/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Sys.CompPeriod
public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Smoothing

/-!
# Limits of source solutions with liftable data have liftable time-`T` values (internal)

Lam–Lou §2.3, the extension of the period map from `liftSet` to its closure
`X`. `mem_liftSet_of_tendsto`: let `w_n` be source solutions on `[0, 2T]` (zero-order coefficient
`0`) with liftable data `y_n → y` in `C(Ω̄)`, continuous sources `F_n → F` uniformly on
`Ω̄ × [0, 2T]` (`F` continuous), and `w_n(·, T) → v` pointwise. Then `v ∈ liftSet`, and in fact
`v = Φ_T ȳ + z(·, T)` with `Φ_T` the linear period map on `X` (`Ch02Evol.periodOp`) and `z` the
zero-initial solution with source `F`.

Proof: `w_n = h_n + z_n` with `h_n` homogeneous (`h_n(·, T) = liftOp y_n = Φ_T y_n → Φ_T ȳ`,
continuity of `Φ_T`) and `z_n` zero-initial with source `F_n` (`|z_n − z| ≤ e^{2kT} 2T ε`,
`IsSrcSol.abs_le`); `Φ_T ȳ ∈ liftSet` (`Ch02Eig.periodOp_mem_liftSet`, the linear smoothing
statement) and `z(·, T) ∈ liftSet` (`Ch03Per.src_mem_liftSet`).

This is the route "data in `liftSet` plus uniform continuity": no
homogeneous class solution with data in `X \ liftSet` is needed.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Sys.mem_liftSet_of_tendsto`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Sys

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open ReactionDiffusionLib.LamLou.Internal.Ch02Evol ReactionDiffusionLib.LamLou.Internal.Ch03Per
open scoped NNReal

variable {N : ℕ} {hN : 0 < N} {Ω : Set (EuclideanSpace ℝ (Fin N))} {α : ℝ≥0} {κ K δ θ : ℝ}
  {aK : ℝ × (Fin N → ℝ) → Matrix (Fin N) (Fin N) ℝ} {bK : Fin N → ℝ × (Fin N → ℝ) → ℝ}
  {cK : ℝ × (Fin N → ℝ) → ℝ} {β : Fin N → ℝ × (Fin N → ℝ) → ℝ} {γ : ℝ × (Fin N → ℝ) → ℝ}
  {q T lam Λ k : ℝ} {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

variable [CompactSpace (closure Ω)]

/-- **Limits of source solutions with liftable data have liftable time-`T` values.** See the
module docstring. -/
theorem mem_liftSet_of_tendsto
    (S : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q T lam Λ k a b p (fun _ => 0) p0)
    (S₂ : EvolSetting hN Ω α κ K δ θ aK bK cK β γ q (2 * T) lam Λ k a b p (fun _ => 0) p0)
    (hβper : ∀ i (s : ℝ) (y : Fin N → ℝ), β i (s + T, y) = β i (s, y))
    (hγper : ∀ (s : ℝ) (y : Fin N → ℝ), γ (s + T, y) = γ (s, y))
    {y : ℕ → C(closure Ω, ℝ)} (hy : ∀ n, y n ∈ liftSet Ω β γ q T) {y₀ : C(closure Ω, ℝ)}
    (hylim : Tendsto y atTop (𝓝 y₀))
    {F : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℝ} {F₀ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hF₀ : ContinuousOn F₀ (closure Ω ×ˢ Icc 0 (2 * T)))
    (hFlim : ∀ ε > 0, ∀ᶠ n in atTop, ∀ X ∈ closure Ω ×ˢ Icc 0 (2 * T), |F n X - F₀ X| ≤ ε)
    {w : ℕ → EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hw : ∀ n, IsSrcSol Ω a b p (fun _ => 0) p0 0 (2 * T) (F n) (w n))
    (hw0 : ∀ n, ∀ x : closure Ω, w n (x, 0) = y n x) {v : C(closure Ω, ℝ)}
    (hv : ∀ x : closure Ω, Tendsto (fun n => w n (x, T)) atTop (𝓝 (v x))) :
    v ∈ liftSet Ω β γ q T := by
  have hT := S.hT
  have hk := S₂.evol.hk
  -- the closure point
  have hymem : y₀ ∈ (absSpace (liftSet Ω β γ q T) : Set C(closure Ω, ℝ)) := by
    rw [absSpace, Submodule.topologicalClosure_coe]
    exact mem_closure_of_tendsto hylim (Eventually.of_forall hy)
  set yb : absSpace (liftSet Ω β γ q T) := ⟨y₀, hymem⟩ with hyb
  have hyinc : Tendsto (fun n => absIncl (liftSet Ω β γ q T) ⟨y n, hy n⟩) atTop (𝓝 yb) := by
    rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff]
    exact hylim
  have hP := ((periodOp S).continuous.tendsto yb).comp hyinc
  -- the homogeneous parts
  have hu₂ : ∀ n, y n ∈ liftSet Ω β γ q (2 * T) := fun n =>
    liftSet_mono S.hΩ hT (by linarith) (hy n)
  choose h hh hh0 using fun n => EvolSetting.exists_hom_srcSol S₂ (hu₂ n)
  have hhT : ∀ n (x : closure Ω), periodOp S (absIncl _ ⟨y n, hy n⟩) x = h n (x, T) := by
    intro n x
    rw [periodOp_coe]
    exact liftOp_apply S ⟨y n, hy n⟩ ((hh n).mono_right (by linarith)).isEvolSol
      (fun x => hh0 n x) x
  -- the zero-initial parts
  obtain ⟨z, hz, hz0⟩ := EvolSetting.exists_zero_srcSol S₂ F₀ hF₀
  have hzn : ∀ n, IsSrcSol Ω a b p (fun _ => 0) p0 0 (2 * T) (F n) (fun X => w n X - h n X) :=
    fun n => ((hw n).sub (hh n)).congr_src fun X _ => sub_zero _
  have hzlim : ∀ x : closure Ω, Tendsto (fun n => w n (x, T) - h n (x, T)) atTop
      (𝓝 (z (x, T))) := by
    intro x
    rw [Metric.tendsto_atTop]
    intro ε hε
    set C : ℝ := Real.exp (k * (2 * T)) * (2 * T) + 1 with hC
    have hC0 : 0 < C := by positivity
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hFlim (ε / (2 * C)) (by positivity))
    refine ⟨n₀, fun n hn => ?_⟩
    have hd := ((hzn n).sub hz).abs_le S₂.evol (M := 0) (G := ε / (2 * C)) le_rfl
      (by positivity) (fun X hX => hn₀ n hn X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩)
      (fun y' hy' => by
        simp [hw0 n ⟨y', hy'⟩, hh0 n ⟨y', hy'⟩, hz0 y' hy']) x x.2 T ⟨hT.le, by linarith⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt hd ?_
    have he : Real.exp (k * (T - 0)) ≤ Real.exp (k * (2 * T)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (by linarith) hk)
    have hε2 : 0 < ε / (2 * C) := by positivity
    calc Real.exp (k * (T - 0)) * (0 + ε / (2 * C) * (T - 0))
        ≤ Real.exp (k * (2 * T)) * (ε / (2 * C) * (2 * T)) := by
          rw [zero_add]
          exact mul_le_mul he (by nlinarith) (by positivity) (Real.exp_pos _).le
      _ = (Real.exp (k * (2 * T)) * (2 * T)) * (ε / (2 * C)) := by ring
      _ ≤ C * (ε / (2 * C)) := by gcongr; linarith
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  -- identification of the limit
  obtain ⟨w', hw', hw'eq⟩ := src_mem_liftSet S S₂ hβper hγper hF₀ hz (fun x hx => hz0 x hx)
  have hPm := Ch02Eig.periodOp_mem_liftSet S S₂ hβper hγper yb
  have hveq : v = periodOp S yb + w' := by
    ext x
    have h1 : Tendsto (fun n => w n (x, T)) atTop (𝓝 (periodOp S yb x + z (x, T))) := by
      have h2 := ((continuous_eval_const x).tendsto _).comp hP
      have h3 := h2.add (hzlim x)
      refine h3.congr fun n => ?_
      simp only [Function.comp_apply, hhT n x]
      ring
    rw [ContinuousMap.add_apply, hw'eq x]
    exact tendsto_nhds_unique (hv x) h1
  rw [hveq]
  exact add_mem hPm hw'

end ReactionDiffusionLib.LamLou.Internal.Ch02Sys

end
