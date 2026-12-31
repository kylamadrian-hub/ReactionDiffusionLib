/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.Branch
public import ReactionDiffusionLib.LamLou.Internal.Ch02Param.ResolventPert
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The eigenvalue branch with a Banach parameter (internal)

Lam–Lou, Theorem 2.3.1 (p. 52, step 5), joint dependence of `λ(d, q)`, abstract part. The book uses
the continuity of `∂_d λ(d, q)` jointly in the diffusion rate `d` and the potential `q`. Here:

* `exists_branch_pertRes_banach`: `exists_branch_pertRes` (`Ch02Param.PertBranch`) with the
  real parameter replaced by a parameter `s` in a Banach space `S` (for the potential:
  `S = ℝ × L^∞`, `σ(d, g) = d`, `A(d, g) = M_g`); same proof;
* `exists_gap_of_contDiffAt`: if `Ψ : ℝ × G → ℝ` is `C¹` at `(d₀, g₀)` and
  `∂_d Ψ(d₀, g₀) < 0`, then `Ψ(d₂, g) < Ψ(d₀, g)` for `g` near `g₀` and `d₀ < d₂ < d₀ + r`
  (continuity of the partial derivative and the mean value theorem).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.exists_branch_pertRes_banach`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Thm231.exists_gap_of_contDiffAt`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

open Filter Set ReactionDiffusionLib.LamLou.Internal.Ch02Param
open scoped ContDiff Topology

variable {S X Y : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- **The branch for the perturbed resolvent family, Banach parameter.** As
`Ch02Param.exists_branch_pertRes`, with `s ∈ S`. -/
theorem exists_branch_pertRes_banach {R0 B : X →L[ℝ] X} (hR0 : IsCompactOperator R0)
    (RY : X →L[ℝ] Y) {σ : S → ℝ} {A : S → X →L[ℝ] X} {s0 : S} {d0 : ℝ} (hσ0 : σ s0 = d0)
    {n : WithTop ℕ∞} (hn : n ≠ 0) (hσ : ContDiffAt ℝ n σ s0) (hA : ContDiffAt ℝ n A s0)
    {ℓ : X →L[ℝ] ℝ} {k lam0 : ℝ} {φ0 : X}
    (heq : φ0 - R0 ((lam0 + k) • φ0 + A s0 φ0) = 0) (hnorm : ℓ φ0 = 1)
    (hker : ∀ w, w - R0 ((lam0 + k) • w + A s0 w) = 0 → ∃ t : ℝ, w = t • φ0)
    (hv : ∀ w, w - R0 ((lam0 + k) • w + A s0 w) ≠ R0 φ0) :
    ∃ Ψ : S → ℝ × X, ContDiffAt ℝ n Ψ s0 ∧ Ψ s0 = (lam0, φ0) ∧
      (∀ᶠ s in 𝓝 s0, |σ s - d0| * ‖B‖ < 1 ∧
        (Ψ s).2 = pertRes R0 B d0 (σ s) (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2) ∧
        ℓ (Ψ s).2 = 1) ∧
      Tendsto (fun s => pertRes RY B d0 (σ s) (((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2))
        (𝓝 s0) (𝓝 (RY ((lam0 + k) • φ0 + A s0 φ0))) := by
  have hR : ContDiffAt ℝ n (fun s => pertRes R0 B d0 (σ s)) s0 :=
    (contDiffAt_pertRes R0 B (s := σ s0) (by simp [hσ0])).comp s0 hσ
  have hRs0 : pertRes R0 B d0 (σ s0) = R0 := by rw [hσ0, pertRes_self]
  obtain ⟨Ψ, hΨ, hΨ0, hbr, -⟩ := exists_branch (R := fun s => pertRes R0 B d0 (σ s)) hn hR hA
    (by rwa [hRs0]) (ℓ := ℓ) (k := k) (lam0 := lam0) (φ0 := φ0)
    (by rwa [hRs0]) hnorm (by rwa [hRs0]) (by rwa [hRs0])
  have hsmall : ∀ᶠ s in 𝓝 s0, |σ s - d0| * ‖B‖ < 1 := by
    have hc : ContinuousAt (fun s : S => |σ s - d0| * ‖B‖) s0 :=
      ((hσ.continuousAt.sub continuousAt_const).abs).mul continuousAt_const
    exact hc.eventually_lt continuousAt_const (by simp [hσ0])
  refine ⟨Ψ, hΨ, hΨ0, ?_, ?_⟩
  · filter_upwards [hsmall, hbr] with s hs hb
    exact ⟨hs, (famMap_eq_zero_iff.1 hb).1, (famMap_eq_zero_iff.1 hb).2⟩
  · have hRY : ContinuousAt (fun s => pertRes RY B d0 (σ s)) s0 :=
      ((contDiffAt_pertRes RY B (s := σ s0) (by simp [hσ0]) (n := 0)).comp s0
        (hσ.of_le bot_le)).continuousAt
    have hΨc := hΨ.continuousAt
    have hg : ContinuousAt (fun s => ((Ψ s).1 + k) • (Ψ s).2 + A s (Ψ s).2) s0 :=
      (((continuous_fst.continuousAt.comp hΨc).add continuousAt_const).smul
        (continuous_snd.continuousAt.comp hΨc)).add
        (hA.continuousAt.clm_apply (continuous_snd.continuousAt.comp hΨc))
    have := hRY.clm_apply hg
    rw [ContinuousAt, hσ0, pertRes_self, hΨ0] at this
    exact this

omit [CompleteSpace S] in
/-- **A negative partial derivative persists.** If `Ψ : ℝ × S → ℝ` is `C¹` at `(d₀, g₀)` and
`d ↦ Ψ(d, g₀)` has derivative `D < 0` at `d₀`, then there is `r > 0` with
`Ψ(d₂, g) < Ψ(d₀, g)` whenever `‖g − g₀‖ < r` and `d₀ < d₂ < d₀ + r`. -/
theorem exists_gap_of_contDiffAt {Ψ : ℝ × S → ℝ} {d0 : ℝ} {g0 : S}
    (hΨ : ContDiffAt ℝ 1 Ψ (d0, g0)) {D : ℝ} (hD : D < 0)
    (hder : HasDerivAt (fun d => Ψ (d, g0)) D d0) :
    ∃ r : ℝ, 0 < r ∧ ∀ g : S, ‖g - g0‖ < r → ∀ d2 : ℝ, d0 < d2 → d2 < d0 + r →
      Ψ (d2, g) < Ψ (d0, g) := by
  obtain ⟨f', ⟨u, hu, hf'⟩, hf'c⟩ :=
    (contDiffAt_succ_iff_hasFDerivAt (n := 0)).1 (by simpa using hΨ)
  set p : ℝ × S → ℝ := fun s => f' s (1, 0) with hp
  have hpc : ContinuousAt p (d0, g0) := hf'c.continuousAt.clm_apply continuousAt_const
  have hp0 : p (d0, g0) = D := by
    have h1 : HasDerivAt (fun d => Ψ (d, g0)) (f' (d0, g0) (1, 0)) d0 := by
      have hi : HasDerivAt (fun d : ℝ => ((d, g0) : ℝ × S)) ((1 : ℝ), (0 : S)) d0 :=
        (hasDerivAt_id d0).prodMk (hasDerivAt_const d0 g0)
      exact (hf' _ (mem_of_mem_nhds hu)).comp_hasDerivAt d0 hi
    exact h1.unique hder
  have hev : ∀ᶠ s in 𝓝 (d0, g0), s ∈ u ∧ p s < D / 2 :=
    Filter.Eventually.and hu
      (hpc.eventually (gt_mem_nhds (show p (d0, g0) < D / 2 by rw [hp0]; linarith)))
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨r, hr, fun g hg d2 hd2 hd2r => ?_⟩
  have hin : ∀ t ∈ Icc d0 d2, ((t, g) : ℝ × S) ∈ u ∧ p (t, g) < D / 2 := fun t ht => by
    refine hball ?_
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
    refine ⟨?_, hg⟩
    rw [abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hderiv : ∀ t ∈ Icc d0 d2, HasDerivAt (fun d => Ψ (d, g)) (p (t, g)) t := fun t ht => by
    have hi : HasDerivAt (fun d : ℝ => ((d, g) : ℝ × S)) ((1 : ℝ), (0 : S)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t g)
    exact (hf' _ (hin t ht).1).comp_hasDerivAt t hi
  obtain ⟨c, hc, hcs⟩ := exists_hasDerivAt_eq_slope (fun d => Ψ (d, g)) (fun t => p (t, g)) hd2
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
  have hneg : p (c, g) < 0 := (hin c (Ioo_subset_Icc_self hc)).2.trans (by linarith)
  rw [hcs] at hneg
  have hpos : 0 < d2 - d0 := by linarith
  have := (div_neg_iff.1 hneg)
  rcases this with ⟨-, h⟩ | ⟨h, -⟩
  · linarith
  · linarith

omit [NormedSpace ℝ S] [CompleteSpace S] in
/-- A neighbourhood of `(a, b)` in `ℝ × S` contains a product of balls of equal radius. -/
theorem exists_radius_of_eventually {p : ℝ × S → Prop} {a : ℝ} {b : S}
    (h : ∀ᶠ s in 𝓝 (a, b), p s) :
    ∃ r : ℝ, 0 < r ∧ ∀ (d : ℝ) (g : S), |d - a| < r → ‖g - b‖ < r → p (d, g) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 h
  refine ⟨r, hr, fun d g hd hg => hball ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm]
  exact ⟨hd, hg⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm231

end
