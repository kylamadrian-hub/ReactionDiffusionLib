/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem228Super
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225Main
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Ch01.Prop1_3_16
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# Lam–Lou, Lemma 2.2.8: the small diffusion limit (internal)

Lam–Lou, Lemma 2.2.8 (p. 40): `lim_{d→0+} λ₁ = −max_{Ω̄} ĉ`.

* Upper half, as in the book: `λ₁(d) ≤ μ₁(d)` (Lemma 2.2.5, internal `lem_2_2_5`), with `μ₁(d)`
  the principal eigenvalue of `−dΔ − ĉ` (Theorem 1.3.6), and `μ₁(d) → −max ĉ` as
  `d → 0+` (Proposition 1.3.16).
* Lower half (the argument differs from the book's, no blow-up): comparison with the explicit smooth
  supersolution of `lower_eventually`; for `N = 0` from the lower bound of Lemma 2.2.1.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti.PDE
open scoped NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- **Lemma 2.2.8** (internal form of the statement). -/
theorem lem_2_2_8 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam1 : ℝ → ℝ}
    (hlam1 : ∀ d : ℝ, 0 < d → IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      (lam1 d)) :
    Tendsto lam1 (𝓝[>] 0) (𝓝 (-sSup ((fun x => ∫ t in (0 : ℝ)..1, c (x, t)) '' Ω))) := by
  obtain ⟨K, hK⟩ := hc
  set ĉ : E → ℝ := fun x => ∫ t in (0 : ℝ)..1, c (x, t) with hĉdef
  have hĉH : HolderOnWith K α ĉ (closure Ω) := Ch02Qual.holderOnWith_timeAvg hα hK
  have hĉc : ContinuousOn ĉ (closure Ω) := hĉH.continuousOn hα
  set L : ℝ := -sSup (ĉ '' Ω) with hL
  -- the elliptic eigenvalues `μ₁(d)` of `−dΔ − ĉ`
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have hex : ∀ d : ℝ, 0 < d → ∃ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 ĉ (fun x => -inwardUnitNormal Ω x) 0 μ :=
    fun d hd => lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
      SmallDiffusion.ell_smul_one hd, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
      ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  set μf : ℝ → ℝ := fun d => if hd : 0 < d then Classical.choose (hex d hd) else 0 with hμf
  have hμf : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 ĉ (fun x => -inwardUnitNormal Ω x) 0
      (μf d) := fun d hd => by
    simp only [hμf, hd, ↓reduceDIte]
    exact Classical.choose_spec (hex d hd)
  have hμt : Tendsto μf (𝓝[>] 0) (𝓝 L) := by
    refine (lamlou_prop_1_3_16 hΩ hα hα1 ⟨K, hĉH.mono subset_closure⟩ (p0 := 0)
      (fun _ _ => le_rfl) ⟨continuousOn_const, contDiffOn_const, 0, fun x _ => by simp,
        fun x _ y _ => by simp⟩).2 μf hμf
  have hup : ∀ d : ℝ, 0 < d → lam1 d ≤ μf d := fun d hd =>
    (lem_2_2_5 hΩ hα ⟨K, hK⟩ hcper hd (hlam1 d hd) (hμf d hd)).1
  -- the lower half
  have hlow : ∀ ε : ℝ, 0 < ε → ∀ᶠ d in 𝓝[>] 0, L - ε ≤ lam1 d := by
    intro ε hε
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hsub : ∀ x : EuclideanSpace ℝ (Fin 0), x = 0 := fun x => Subsingleton.elim _ _
      obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
      have hΩe : Ω = {0} := by
        ext x
        simp only [mem_singleton_iff]
        exact ⟨fun _ => hsub x, fun h => by rw [h, ← hsub x₀]; exact hx₀⟩
      filter_upwards [self_mem_nhdsWithin] with d hd
      have h1 := Ch02Qual.lem_2_2_1_lower hΩ hα ⟨K, hK⟩ hcper hd (hlam1 d hd)
      simp only [hΩe, image_singleton, csSup_singleton] at h1
      simp only [hL, hΩe, image_singleton, csSup_singleton, hĉdef]
      linarith
    · obtain ⟨d₀, hd₀, h⟩ := lower_eventually hN hΩ hα ⟨K, hK⟩ hcper hlam1 hε
      filter_upwards [Ioo_mem_nhdsGT hd₀] with d hd
      exact h d hd.1 hd.2
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hlow ((L - a) / 2) (by linarith)] with d hd
    linarith
  · filter_upwards [(tendsto_order.1 hμt).2 a ha, self_mem_nhdsWithin] with d h1 h2
    exact (hup d h2).trans_lt h1

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
