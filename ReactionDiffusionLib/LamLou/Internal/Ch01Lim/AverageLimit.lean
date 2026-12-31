/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch01Cmp.Sattinger
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The monotone limit `u_∞` (Lam–Lou, Corollary 1.2.4, second part)

Lam–Lou, Corollary 1.2.4 (p. 11): if `u_0` is a subequilibrium (resp. superequilibrium) in the
generalized sense, then `t ↦ u(x, t)` is nondecreasing (resp. nonincreasing); "if `T = ∞`, and
`sup_{t≥0} ‖u(·, t)‖_{L^∞(Ω)} < +∞`, … then `u_∞(x) := lim_{t→∞} u(x, t)`" exists.

Here, from the first part (`Ch01Cmp.monotoneOn_of_subequilibrium`,
`Ch01Cmp.antitoneOn_of_superequilibrium`), the monotonicity holds on `Ω̄` by continuity, the
pointwise limit `u_∞` exists on `Ω̄` and `|u_∞| ≤ M`, and the time average
`w_t = ∫_t^{t+1} u(·, s) ds` lies between `u(·, t)` and `u(·, t + 1)`, so that
`|u(x, t + 1) − u_∞(x)| ≤ |w_t(x) − u_∞(x)|`. Hence uniform convergence of `w_t` to `u_∞`
gives uniform convergence of `u(·, t)` (`tendstoUniformlyOn_of_average`).

## Main statements

* `exists_limit_average`
* `tendstoUniformlyOn_of_average`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- If `|u(x, t + 1) − u_∞(x)| ≤ |w_t(x) − u_∞(x)|` for `t ≥ 0` on `K` and `w_t → u_∞`
uniformly on `K`, then `u(·, t) → u_∞` uniformly on `K`. -/
theorem tendstoUniformlyOn_of_average {u : E × ℝ → ℝ} {uinf : E → ℝ} {K : Set E}
    (hsand : ∀ t : ℝ, 0 ≤ t → ∀ x ∈ K,
      |u (x, t + 1) - uinf x| ≤ |(∫ s in t..t + 1, u (x, s)) - uinf x|)
    (hw : TendstoUniformlyOn (fun t x => ∫ s in t..t + 1, u (x, s)) uinf atTop K) :
    TendstoUniformlyOn (fun t x => u (x, t)) uinf atTop K := by
  rw [Metric.tendstoUniformlyOn_iff] at hw ⊢
  intro ε hε
  have h := (tendsto_atTop_add_const_right atTop (-1) tendsto_id).eventually
    ((hw ε hε).and (eventually_ge_atTop 0))
  filter_upwards [h] with t ht x hx
  have h1 := hsand (id t + -1) ht.2 x hx
  have h2 := ht.1 x hx
  rw [show id t + -1 + 1 = t by simp] at h1 h2
  rw [Real.dist_eq] at h2 ⊢
  rw [abs_sub_comm] at h2
  rw [abs_sub_comm]
  exact h1.trans_lt h2

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {f : E → ℝ → E → ℝ} {u : E × ℝ → ℝ}

/-- **The monotone limit** (proof of Lam–Lou, Corollary 1.2.4, second part). Under the
hypotheses of the corollary (except the bound on `f`), `u(x, t)` converges as `t → ∞` for every
`x ∈ Ω̄` to some `u_∞(x)`, with `|u_∞| ≤ M` on `Ω̄` whenever `|u| ≤ M` on `Ω × [0, ∞)`, and the
time averages satisfy `|u(x, t + 1) − u_∞(x)| ≤ |∫_t^{t+1} u(x, s) ds − u_∞(x)|` on `Ω̄` for
`t ≥ 0`. -/
theorem exists_limit_average (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hf_cont : ContinuousOn (fun z : E × ℝ × E => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω, Differentiable ℝ (fun q : ℝ × E => f x q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M,
      ∀ ξ : E, deriv (fun σ => f x σ ξ) s ≤ K)
    (hu_cont : ContinuousOn u (closure Ω ×ˢ Ici 0))
    (hu_sol : ∀ T : ℝ, 0 < T →
      IsParabolicClassicalSubsolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalSupersolution (Ω ×ˢ Ioc 0 T)
          (fun X => a X.1) (fun X => b X.1) (fun X => c X.1)
          (fun X s q => f X.1 s q) u ∧
        IsParabolicClassicalBoundarySubsolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u ∧
        IsParabolicClassicalBoundarySupersolution Ω (Ioc 0 T) (Ioc 0 T)
          (fun X => p X.1) (fun X => p0 X.1) (fun _ => 0) u)
    (h0 : IsObliqueGenSubequilibrium Ω a b c p p0 f (fun x => u (x, 0)) ∨
      IsObliqueGenSuperequilibrium Ω a b c p p0 f (fun x => u (x, 0)))
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, |u (x, t)| ≤ M) :
    ∃ uinf : E → ℝ,
      (∀ x ∈ closure Ω, Tendsto (fun t => u (x, t)) atTop (𝓝 (uinf x))) ∧
      (∀ M : ℝ, (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, |u (x, t)| ≤ M) →
        ∀ x ∈ closure Ω, |uinf x| ≤ M) ∧
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure Ω,
        |u (x, t + 1) - uinf x| ≤ |(∫ s in t..t + 1, u (x, s)) - uinf x| := by
  have hslice : ∀ s : ℝ, 0 ≤ s → ContinuousOn (fun y => u (y, s)) (closure Ω) := fun s hs =>
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, hs⟩
  have hsub : ∀ T : ℝ, 0 < T → ContinuousOn u (closure Ω ×ˢ Icc 0 T) := fun T _ =>
    hu_cont.mono (prod_mono le_rfl Icc_subset_Ici_self)
  -- monotonicity on `Ω̄`
  have hmono : (∀ x ∈ closure Ω, MonotoneOn (fun t => u (x, t)) (Ici 0)) ∨
      (∀ x ∈ closure Ω, AntitoneOn (fun t => u (x, t)) (Ici 0)) := by
    rcases h0 with heq | heq
    · refine Or.inl fun x hx s hs s' hs' hss' => ?_
      have hs0 : (0 : ℝ) ≤ s := hs
      have hs0' : (0 : ℝ) ≤ s' := hs'
      refine le_on_closure (fun y hy => ?_) (hslice s hs0) (hslice s' hs0') hx
      have hT : (0 : ℝ) < s' + 1 := by linarith
      obtain ⟨h1, h2, h3, h4⟩ := hu_sol (s' + 1) hT
      exact Ch01Cmp.monotoneOn_of_subequilibrium hset hf_cont hf_diff hf_s hT (hsub _ hT)
        h1 h2 h3 h4 heq y hy ⟨hs0, by linarith⟩ ⟨hs0', by linarith⟩ hss'
    · refine Or.inr fun x hx s hs s' hs' hss' => ?_
      have hs0 : (0 : ℝ) ≤ s := hs
      have hs0' : (0 : ℝ) ≤ s' := hs'
      refine le_on_closure (fun y hy => ?_) (hslice s' hs0') (hslice s hs0) hx
      have hT : (0 : ℝ) < s' + 1 := by linarith
      obtain ⟨h1, h2, h3, h4⟩ := hu_sol (s' + 1) hT
      exact Ch01Cmp.antitoneOn_of_superequilibrium hset hf_cont hf_diff hf_s hT (hsub _ hT)
        h1 h2 h3 h4 heq y hy ⟨hs0, by linarith⟩ ⟨hs0', by linarith⟩ hss'
  -- the bound on `Ω̄`
  have hbddc : ∀ M : ℝ, (∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, |u (x, t)| ≤ M) →
      ∀ t : ℝ, 0 ≤ t → ∀ x ∈ closure Ω, |u (x, t)| ≤ M := fun M hM t ht x hx =>
    le_on_closure (fun y hy => hM t ht y hy) (hslice t ht).abs continuousOn_const hx
  obtain ⟨M, hM⟩ := hbdd
  -- existence of the limit
  have hlim : ∀ x ∈ closure Ω, ∃ L, Tendsto (fun t => u (x, t)) atTop (𝓝 L) := by
    intro x hx
    have hev : (fun t => u (x, max t 0)) =ᶠ[atTop] fun t => u (x, t) := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      rw [max_eq_left ht]
    have hmem : ∀ t : ℝ, max t 0 ∈ Ici (0 : ℝ) := fun t => le_max_right t 0
    have hbd : ∀ t : ℝ, |u (x, max t 0)| ≤ M := fun t => hbddc M hM _ (hmem t) x hx
    rcases hmono with hm | hm
    · have hmon : Monotone fun t => u (x, max t 0) := fun s s' hss' =>
        hm x hx (hmem s) (hmem s') (max_le_max hss' le_rfl)
      refine ⟨_, (tendsto_atTop_ciSup hmon ⟨M, ?_⟩).congr' hev⟩
      rintro _ ⟨t, rfl⟩
      exact (le_abs_self _).trans (hbd t)
    · have hmon : Antitone fun t => u (x, max t 0) := fun s s' hss' =>
        hm x hx (hmem s) (hmem s') (max_le_max hss' le_rfl)
      refine ⟨_, (tendsto_atTop_ciInf hmon ⟨-M, ?_⟩).congr' hev⟩
      rintro _ ⟨t, rfl⟩
      exact neg_le.mp ((neg_le_abs _).trans (hbd t))
  set uinf : E → ℝ := fun x => limUnder atTop (fun t => u (x, t)) with huinf
  have htend : ∀ x ∈ closure Ω, Tendsto (fun t => u (x, t)) atTop (𝓝 (uinf x)) :=
    fun x hx => tendsto_nhds_limUnder (hlim x hx)
  refine ⟨uinf, htend, fun M' hM' x hx => ?_, fun t ht x hx => ?_⟩
  · refine le_of_tendsto (htend x hx).abs ?_
    filter_upwards [eventually_ge_atTop 0] with s hs
    exact hbddc M' hM' s hs x hx
  · have h1 : t ≤ t + 1 := by linarith
    have hcI : ContinuousOn (fun s => u (x, s)) (Icc t (t + 1)) :=
      hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun s hs => ⟨hx, ht.trans hs.1⟩
    have hint := hcI.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h1
    have hconst : ∀ r : ℝ, ∫ _ in t..t + 1, r = r := fun r => by simp
    rcases hmono with hm | hm
    · have hup : (∫ s in t..t + 1, u (x, s)) ≤ u (x, t + 1) := by
        calc _ ≤ ∫ _ in t..t + 1, u (x, t + 1) :=
              intervalIntegral.integral_mono_on h1 hint intervalIntegrable_const fun s hs =>
                hm x hx (ht.trans hs.1) (by simp; linarith) hs.2
          _ = u (x, t + 1) := hconst _
      have hlim' : u (x, t + 1) ≤ uinf x := by
        refine ge_of_tendsto (htend x hx) ?_
        filter_upwards [eventually_ge_atTop (t + 1)] with s hs
        exact hm x hx (by simp; linarith) (by simp; linarith) hs
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
      linarith
    · have hup : u (x, t + 1) ≤ ∫ s in t..t + 1, u (x, s) := by
        calc u (x, t + 1) = ∫ _ in t..t + 1, u (x, t + 1) := (hconst _).symm
          _ ≤ _ := intervalIntegral.integral_mono_on h1 intervalIntegrable_const hint
                fun s hs => hm x hx (ht.trans hs.1) (by simp; linarith) hs.2
      have hlim' : uinf x ≤ u (x, t + 1) := by
        refine le_of_tendsto (htend x hx) ?_
        filter_upwards [eventually_ge_atTop (t + 1)] with s hs
        exact hm x hx (by simp; linarith) (by simp; linarith) hs
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
      linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
