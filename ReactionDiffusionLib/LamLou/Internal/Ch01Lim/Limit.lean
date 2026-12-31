/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSubequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueGenSuperequilibrium
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalSupersolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySubsolution
public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicClassicalBoundarySupersolution
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.LimitCalc
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.Average
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.AverageCalc
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.AverageLimit
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ClassicalStrong
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.ClassicalStrongEstimate
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealSolver
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.GradBound
import ReactionDiffusionLib.LamLou.Internal.EigenfunctionLimit.NeumannEstimate
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p

/-!
# Identification of the limit (Lam–Lou, Corollary 1.2.4, second part)

Lam–Lou, Corollary 1.2.4 (p. 11). In the book: if `T = ∞`,
`sup_{t≥0} ‖u(·, t)‖_{L^∞(Ω)} < +∞` and
`limsup_{t→∞} ‖f(·, u(·, t), Du(·, t))‖_{L^∞(Ω)} < +∞`, then `u(·, t)` converges in `C(Ω̄)`
to `u_∞(x) := lim_{t→∞} u(x, t)`; moreover `u_∞ ∈ W^{2,p}(Ω)` satisfies `B u_∞ = 0` in the
classical sense and is a strong solution of (1.16) `L u_∞ = f(x, u_∞, Du_∞)` in `Ω`.

This file proves the conclusion for `N ≥ 1` from the uniform interior gradient bounds (a uniform
interior `C^{1+α}` bound for `u(·, s)`, `s` large), taken here as a hypothesis:

1. by the interior bounds and the mean value interpolation, `u_∞` is differentiable in `Ω` and
   `∇u(·, s) → ∇u_∞` pointwise in `Ω` (`exists_hasGradientAt_of_holder`);
2. with `H = f(x, u_∞, ∇u_∞)` (bounded), `V` is the `W^{2,N+3}` solution of
   `(L + λ) V = H + λ u_∞`, `B V = 0`;
3. the time averages `w_t = ∫_t^{t+1} u(·, s) ds` solve `L w_t = g_t`, `B w_t = 0`, with
   `g_t → H` pointwise and boundedly in `Ω`, so `‖w_t − V‖_{W^{2,N+3}} → 0`
   (`exists_w2p_estimate_sub`) and `w_t → V` uniformly on `Ω̄` (Sobolev imbedding,
   `exists_sup_bound`); hence `u_∞ = V` on `Ω̄` and `u(·, t) → u_∞` uniformly;
4. `H` is continuous on `Ω̄`, and `V` is the strong solution with data `H + λV` for every
   exponent (`setting_exists_strong_of_w2p` and uniqueness).

## Main statements

* `limit_identification_of_interior`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology Metric MeasureTheory InnerProductSpace
  ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal NNReal Interval

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- If `‖φ_t − ψ‖_q ≤ C X_t` with `X_t → 0`, then `‖φ_t − ψ'‖_q → 0` (complex form) for `ψ' = ψ`
a.e. -/
theorem tendsto_eLpNorm_ofReal_sub {μ : Measure E} {q : ℝ≥0∞} {φ : ℝ → E → ℝ} {ψ ψ' : E → ℝ}
    (hφ : ∀ᶠ t in atTop, AEStronglyMeasurable (φ t) μ) (hψ' : AEStronglyMeasurable ψ' μ)
    (hψ : ψ' =ᵐ[μ] ψ) {X : ℝ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ∞) (hX : Tendsto X atTop (𝓝 0))
    (hle : ∀ᶠ t in atTop, eLpNorm (fun x => φ t x - ψ x) q μ ≤ C * X t) :
    Tendsto (fun t => eLpNorm (fun x => ((φ t x - ψ' x : ℝ) : ℂ)) q μ) atTop (𝓝 0) := by
  have h0 := ENNReal.Tendsto.const_mul hX (Or.inr hC)
  rw [mul_zero] at h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun _ => zero_le) ?_
  filter_upwards [hle, hφ] with t ht hφt
  refine le_trans (eLpNorm_mono_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable
    (hφt.sub hψ')) ?_) ht
  filter_upwards [hψ] with x hx
  rw [Complex.norm_real, hx]

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}
  {f : E → ℝ → E → ℝ} {u : E × ℝ → ℝ}

/-- **Identification of the limit** (proof of Lam–Lou, Corollary 1.2.4, second part, `N ≥ 1`),
given the uniform interior gradient bounds `hS6`: for every compact `K ⊆ Ω` there are `C` and
`α ∈ (0, 1]` with `‖Du(·, s)‖ ≤ C` and `‖Du(x, s) − Du(y, s)‖ ≤ C ‖x − y‖^α` on `K` for
`s ≥ s₀ + 2`. Hypotheses and conclusion are those of the corollary. -/
theorem limit_identification_of_interior (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N)
    (hf_cont : ContinuousOn (fun z : E × ℝ × E => f z.1 z.2.1 z.2.2) (closure Ω ×ˢ univ))
    (hf_diff : ∀ x ∈ closure Ω, Differentiable ℝ (fun q : ℝ × E => f x q.1 q.2))
    (hf_s : ∀ M : ℝ, ∃ K : ℝ, ∀ x ∈ closure Ω, ∀ s ∈ Icc (-M) M,
      ∀ ξ : E, deriv (fun σ => f x σ ξ) s ≤ K)
    (hp_C1 : ∃ P : E → E, ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    (hp0_C1 : ∃ P0 : E → ℝ, ContDiff ℝ 1 P0 ∧ EqOn p0 P0 (frontier Ω))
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
    (hbdd : ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → ∀ x ∈ Ω, |u (x, t)| ≤ M)
    (hfbdd : ∃ M t₁ : ℝ, 0 < t₁ ∧ ∀ t : ℝ, t₁ ≤ t → ∀ x ∈ Ω,
      |f x (u (x, t)) (gradient (fun y => u (y, t)) x)| ≤ M) {s₀ : ℝ}
    (hS6 : ∀ K : Set E, IsCompact K → K ⊆ Ω → ∃ C α : ℝ, 0 < α ∧ α ≤ 1 ∧
      ∀ s : ℝ, s₀ + 2 ≤ s → ∀ x ∈ K, ∀ y ∈ K,
        ‖fderiv ℝ (fun z => u (z, s)) x‖ ≤ C ∧
        ‖fderiv ℝ (fun z => u (z, s)) x - fderiv ℝ (fun z => u (z, s)) y‖ ≤
          C * ‖x - y‖ ^ α) :
    ∃ uinf : E → ℝ, ContinuousOn uinf (closure Ω) ∧
      TendstoUniformlyOn (fun t x => u (x, t)) uinf atTop (closure Ω) ∧
      (∀ x ∈ Ω, DifferentiableAt ℝ uinf x) ∧
      IsObliqueStrongSolution Ω a b c p p0 uinf
        (fun x => f x (uinf x) (gradient uinf x)) := by
  have hΩo : IsOpen Ω := PrincipalEigen.setting_isOpen hset
  have hΩb : Bornology.IsBounded Ω := PrincipalEigen.setting_isBounded hset
  have hΩm : MeasurableSet Ω := hΩo.measurableSet
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  have : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict.2 hΩv
  have hC2 := PrincipalEigen.setting_isC2Domain hset hN
  have hp := exists_lipschitzOnWith_frontier_of_contDiff hΩb hp_C1
  have hp0 := exists_lipschitzOnWith_frontier_of_contDiff hΩb hp0_C1
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨M, hM⟩ := hbdd
  obtain ⟨Mf, t₁, ht₁, hMf⟩ := hfbdd
  obtain ⟨uinf, hlim, hbnd, hsand⟩ :=
    exists_limit_average hset hf_cont hf_diff hf_s hu_cont hu_sol h0 ⟨M, hM⟩
  have huinf_bd : ∀ x ∈ closure Ω, |uinf x| ≤ M := hbnd M hM
  have hC21 : IsC21On (Ω ×ˢ Ioi 0) u := isC21On_of_classical hΩo fun T hT => (hu_sol T hT).1
  have htime : ∀ x ∈ closure Ω, ContinuousOn (fun s => u (x, s)) (Ici 0) := fun x hx =>
    hu_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩
  have hslice : ∀ s : ℝ, 0 ≤ s → ContinuousOn (fun y => u (y, s)) (closure Ω) := fun s hs =>
    hu_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, hs⟩
  /- (a) differentiability of `u_∞` in `Ω` and convergence of the gradients -/
  have hA : ∀ x ∈ Ω, DifferentiableAt ℝ uinf x ∧
      Tendsto (fun s => gradient (fun y => u (y, s)) x) atTop (𝓝 (gradient uinf x)) := by
    intro x hx
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.1 hΩo x hx
    have hcb : closedBall x (r / 2) ⊆ Ω :=
      (closedBall_subset_ball (half_lt_self hr)).trans hrΩ
    obtain ⟨C, α, hα, -, hCα⟩ := hS6 _ (isCompact_closedBall x (r / 2)) hcb
    obtain ⟨G, hG, hGt⟩ := exists_hasGradientAt_of_holder (φ := fun s y => u (y, s))
      (U := uinf) (s₀ := max (s₀ + 2) 1) (half_pos hr) hα
      (fun s hs y hy => Ch01Gen.IsC21On.differentiableAt_slice hC21 (X := (y, s))
        ⟨hcb hy, mem_Ioi.2 (by linarith [le_max_right (s₀ + 2) 1])⟩)
      (fun s hs y hy => (hCα s ((le_max_left _ _).trans hs) y hy x
        (mem_closedBall_self (half_pos hr).le)).2)
      (fun y hy => hlim y (subset_closure (hcb hy)))
    exact ⟨hG.differentiableAt, by rw [hG.gradient]; exact hGt⟩
  /- the limit `H = f(x, u_∞, ∇u_∞)` of `f(x, u, ∇u)` -/
  obtain ⟨H, hH⟩ : ∃ H : E → ℝ, H = fun x => f x (uinf x) (gradient uinf x) := ⟨_, rfl⟩
  have hFH : ∀ x ∈ Ω, Tendsto (fun s => f x (u (x, s)) (gradient (fun y => u (y, s)) x))
      atTop (𝓝 (H x)) := by
    intro x hx
    have hmem : (x, uinf x, gradient uinf x) ∈ closure Ω ×ˢ (univ : Set (ℝ × E)) :=
      ⟨subset_closure hx, mem_univ _⟩
    rw [hH]
    exact (hf_cont _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨tendsto_const_nhds.prodMk_nhds ((hlim x (subset_closure hx)).prodMk_nhds (hA x hx).2),
        Eventually.of_forall fun s => ⟨subset_closure hx, mem_univ _⟩⟩)
  have hHbd : ∀ x ∈ Ω, |H x| ≤ Mf := fun x hx =>
    le_of_tendsto ((continuous_abs.tendsto _).comp (hFH x hx))
      ((eventually_ge_atTop t₁).mono fun s hs => hMf s hs x hx)
  have hFc : ∀ x ∈ Ω, ContinuousOn
      (fun s => f x (u (x, s)) (gradient (fun y => u (y, s)) x)) (Ioi 0) := by
    intro x hx
    have hD : ContinuousOn (fun X : E × ℝ => fderiv ℝ (fun y => u (y, X.2)) X.1)
        (Ω ×ˢ Ioi 0) := by
      have hc : ContinuousOn (fderiv ℝ u) (Ω ×ˢ Ioi 0) :=
        hC21.2.1.continuousOn_fderiv_of_isOpen hC21.1 le_rfl
      refine (hc.clm_comp (continuousOn_const (c := ContinuousLinearMap.inl ℝ E ℝ))).congr
        fun X hX => ?_
      exact (((hC21.2.1.differentiableOn one_ne_zero X hX).differentiableAt
        (hC21.1.mem_nhds hX)).hasFDerivAt.comp X.1 (Ch01Gen.hasFDerivAt_slice X.2 X.1)).fderiv
    have hgr : ContinuousOn (fun s => gradient (fun y => u (y, s)) x) (Ioi 0) :=
      (toDual ℝ E).symm.continuous.comp_continuousOn (hD.comp
        (continuous_const.prodMk continuous_id).continuousOn fun s hs => ⟨hx, hs⟩)
    exact hf_cont.comp (continuousOn_const.prodMk
      (((htime x (subset_closure hx)).mono Ioi_subset_Ici_self).prodMk hgr))
      fun s _ => ⟨subset_closure hx, mem_univ _⟩
  /- (b) time averages -/
  choose! Dw g hav using fun t (ht : 0 < t) => average_classical hset hf_cont hu_cont hu_sol ht
  have hgc : ∀ t, 0 < t → ContinuousOn (g t) (closure Ω) := fun t ht => (hav t ht).2.2.2.2.2.2.1
  have hwc : ∀ t, 0 < t → ContinuousOn (fun x => ∫ s in t..t + 1, u (x, s)) (closure Ω) :=
    fun t ht => (hav t ht).2.1
  have hwlim : ∀ x ∈ closure Ω,
      Tendsto (fun t => ∫ s in t..t + 1, u (x, s)) atTop (𝓝 (uinf x)) := fun x hx =>
    tendsto_intervalIntegral_of_tendsto (hlim x hx) ((eventually_ge_atTop 0).mono fun t ht =>
      ((htime x hx).mono fun s (hs : s ∈ Icc t (t + 1)) => mem_Ici.2 (le_trans ht hs.1)
        ).intervalIntegrable_of_Icc (by linarith))
  have hglim : ∀ x ∈ Ω, Tendsto (fun t => g t x) atTop (𝓝 (H x)) := by
    intro x hx
    have h1 := tendsto_intervalIntegral_of_tendsto (hFH x hx)
      ((eventually_gt_atTop 0).mono fun t ht => ((hFc x hx).mono
        fun s (hs : s ∈ Icc t (t + 1)) => mem_Ioi.2 (lt_of_lt_of_le ht hs.1)
        ).intervalIntegrable_of_Icc (by linarith))
    have h2 : Tendsto (fun t => u (x, t + 1) - u (x, t)) atTop (𝓝 0) := by
      have := ((hlim x (subset_closure hx)).comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub (hlim x (subset_closure hx))
      rw [sub_self] at this
      exact this
    have h3 := h1.sub h2
    rw [sub_zero] at h3
    refine h3.congr' ((eventually_gt_atTop 0).mono fun t ht => ?_)
    exact ((hav t ht).2.2.2.2.2.2.2.1 x hx).symm
  have hgm : ∀ t, 0 < t → AEStronglyMeasurable (g t) (volume.restrict Ω) := fun t ht =>
    ((hgc t ht).mono subset_closure).aestronglyMeasurable hΩm
  have hnat : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop
  have hHm : AEStronglyMeasurable H (volume.restrict Ω) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n : ℕ => g ((n : ℝ) + 1))
      (fun n => hgm _ (by positivity)) ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx
    exact (hglim x hx).comp hnat
  have huinfm : AEStronglyMeasurable uinf (volume.restrict Ω) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop (f := fun n : ℕ => fun x => u (x, n))
      (fun n => ((hslice n (Nat.cast_nonneg n)).mono subset_closure).aestronglyMeasurable hΩm) ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx
    exact (hlim x (subset_closure hx)).comp tendsto_natCast_atTop_atTop
  /- (c) the `W^{2,N+3}` solution `V` of `(L + λ) V = H + λ u_∞` -/
  set q₀ : ℝ≥0∞ := ENNReal.ofReal ((N : ℝ) + 3) with hq₀
  have hq₀1 : 1 < q₀ := ENNReal.one_lt_ofReal.2 (by linarith)
  have hq₀t : q₀ < ∞ := ENNReal.ofReal_lt_top
  obtain ⟨l1, -, C1, hC1, hest⟩ := exists_w2p_estimate_sub hset hN hp_C1 hp0_C1 hq₀1 hq₀t
  obtain ⟨l2, -, hS2⟩ := PrincipalEigen.setting_exists_w2pSolver hset hN hp hp0 hq₀1 hq₀t
  obtain ⟨l3, -, hS3⟩ :=
    EigenfunctionLimit.setting_exists_strong_of_w2p hset hN hp hp0 (r := (N : ℝ) + 3) le_rfl
  obtain ⟨lam, hlam⟩ : ∃ lam : ℝ, lam = max (max l1 l2) l3 := ⟨_, rfl⟩
  have hl1 : l1 ≤ lam := hlam ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hl2 : l2 ≤ lam := hlam ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hl3 : l3 ≤ lam := hlam ▸ le_max_right _ _
  obtain ⟨Fd, hFd⟩ : ∃ Fd : E → ℝ, Fd = fun x => -(H x + lam * uinf x) := ⟨_, rfl⟩
  have hFdbd : ∀ x ∈ Ω, |Fd x| ≤ Mf + |lam| * M := by
    intro x hx
    rw [hFd, abs_neg]
    calc |H x + lam * uinf x| ≤ |H x| + |lam| * |uinf x| := by
          rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ Mf + |lam| * M := add_le_add (hHbd x hx)
          (mul_le_mul_of_nonneg_left (huinf_bd x (subset_closure hx)) (abs_nonneg _))
  have hFdm' : AEStronglyMeasurable Fd (volume.restrict Ω) := by
    rw [hFd]; exact (hHm.add (huinfm.const_mul lam)).neg
  have hFdm : MemLp Fd q₀ (volume.restrict Ω) := by
    refine MemLp.of_bound hFdm' (Mf + |lam| * M) ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx
    rw [Real.norm_eq_abs]
    exact hFdbd x hx
  obtain ⟨V, DV, D2V, hV⟩ := (hS2 lam hl2).1 Fd hFdm
  /- continuous representatives `Ṽ`, `G̃` of `V`, `DV` -/
  have hWV : HasW2pWeakDerivs Ω q₀ V DV D2V := hV.hasW2pWeakDerivs hΩb hq₀1.le
  obtain ⟨Gt, hGtc, hGtae⟩ :=
    PrincipalEigen.exists_gradRep hN hC2 hΩo hΩb (q := (N : ℝ) + 3) (by linarith) hWV
  set p' : ℝ := 2 * (N + 2) / 3 with hp'
  have hp'1 : 1 ≤ p' := by rw [hp', le_div_iff₀ (by norm_num)]; linarith
  have hp'r : p' ≤ (N : ℝ) + 3 := by rw [hp', div_le_iff₀ (by norm_num)]; linarith
  have hm : 2 - (N + 2 : ℝ) / p' = 1 / 2 := by
    have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
    rw [hp']; field_simp; ring
  obtain ⟨Ch, hCh⟩ := PrincipalEigen.exists_holderRep hN hC2 hΩo hΩb hp'1
    (by rw [hm]; norm_num) (by rw [hm]; norm_num)
  have hWp' : HasW2pWeakDerivs Ω (ENNReal.ofReal p') V DV D2V :=
    PrincipalEigen.hasW2pWeakDerivs_mono_exponent hΩb (ENNReal.one_le_ofReal.2 hp'1)
      (ENNReal.ofReal_le_ofReal hp'r) hWV
  obtain ⟨Vt, hVtc, hVtae, -, -⟩ := hCh V DV D2V hWp'
  have hWVt : HasW2pWeakDerivs Ω q₀ Vt Gt D2V :=
    PrincipalEigen.HasW2pWeakDerivs.congr_ae hWV hVtae hGtae (fun _ _ => ae_eq_refl _)
  obtain ⟨-, hVtd⟩ := PrincipalEigen.contDiffOn_of_hasW2pWeakDerivs hΩo hWVt
    (hVtc.mono subset_closure) fun i => (hGtc i).mono subset_closure
  /- (d) the estimate `‖w_t − V‖_{W^{2,N+3}} → 0` -/
  have hstrong : ∀ t, 0 < t → IsObliqueStrongSolution Ω a b c p p0
      (fun x => ∫ s in t..t + 1, u (x, s)) (g t) := by
    intro t ht
    obtain ⟨h2, hc, hDc, hD, hL, hB, hg, -, -, -⟩ := hav t ht
    exact isObliqueStrongSolution_of_classical hset hN hp_C1 hp0_C1 hg h2 hc hDc hD hL hB
  choose! Dw' D2w' hwit using fun t (ht : 0 < t) => (hstrong t ht).2
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ → ℝ≥0∞, X = fun t => eLpNorm (fun x =>
      -(g t x + lam * ∫ s in t..t + 1, u (x, s)) - Fd x) q₀ (volume.restrict Ω) := ⟨_, rfl⟩
  have hX : Tendsto X atTop (𝓝 0) := by
    rw [hXdef]
    refine tendsto_eLpNorm_zero_of_bound (B := (Mf + 2 * M) + |lam| * M + (Mf + |lam| * M))
      (by positivity) hq₀t.ne ?_ ?_ ?_
    · filter_upwards [eventually_gt_atTop 0] with t ht
      exact ((hgm t ht).add ((((hwc t ht).mono subset_closure).aestronglyMeasurable
        hΩm).const_mul lam)).neg.sub hFdm'
    · filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop t₁] with t ht ht1
      filter_upwards [ae_restrict_mem hΩm] with x hx
      have hg := (hav t ht).2.2.2.2.2.2.2.2.2 Mf M (fun s hs y hy => hMf s (ht1.trans hs) y hy)
        hM x (subset_closure hx)
      have hw := (hav t ht).2.2.2.2.2.2.2.2.1 M hM x (subset_closure hx)
      have hlw : |lam * ∫ s in t..t + 1, u (x, s)| ≤ |lam| * M := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _)
      have e1 := abs_le.1 hg
      have e2 := abs_le.1 hlw
      have e3 := abs_le.1 (hFdbd x hx)
      rw [abs_le]; constructor <;> linarith
    · filter_upwards [ae_restrict_mem hΩm] with x hx
      have h := (((hglim x hx).add ((tendsto_const_nhds (x := lam)).mul
        (hwlim x (subset_closure hx)))).neg).sub (tendsto_const_nhds (x := Fd x))
      have e : -(H x + lam * uinf x) - Fd x = 0 := by rw [hFd, sub_self]
      rw [e] at h
      exact h
  have hest' := fun (t : ℝ) (ht : 0 < t) => hest lam hl1 _ (g t) (hgc t ht) (hstrong t ht)
    (Dw' t) (D2w' t) ((hwit t ht).1 q₀ hq₀1 hq₀t) V Fd DV D2V hFdm hV
  have hW : Tendsto (fun t => ParabolicEmbedding.w21Norm (volume.restrict Ω) ((N : ℝ) + 3)
      (fun x => (((∫ s in t..t + 1, u (x, s)) - Vt x : ℝ) : ℂ)) 0
      (fun i x => ((Dw' t i x - Gt i x : ℝ) : ℂ))
      (fun i j x => ((D2w' t i j x - D2V i j x : ℝ) : ℂ))) atTop (𝓝 0) := by
    refine EigenfunctionLimit.tendsto_w21Norm_zero (by positivity) ?_ (fun i => ?_)
      (fun i j => ?_)
    · refine tendsto_eLpNorm_ofReal_sub ?_ ((hVtc.mono subset_closure).aestronglyMeasurable hΩm)
        hVtae hC1 hX ?_
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact ((hwc t ht).mono subset_closure).aestronglyMeasurable hΩm
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [hXdef]; exact (hest' t ht).2.2
    · refine tendsto_eLpNorm_ofReal_sub ?_ (((hGtc i).mono subset_closure).aestronglyMeasurable
        hΩm) (hGtae i) hC1 hX ?_
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact (((hwit t ht).1 q₀ hq₀1 hq₀t).2.2.1 i).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [hXdef]; exact (hest' t ht).2.1 i
    · refine tendsto_eLpNorm_ofReal_sub ?_ (hWV.2.2.2.1 i j).aestronglyMeasurable
        (ae_eq_refl _) hC1 hX ?_
      · filter_upwards [eventually_gt_atTop 0] with t ht
        exact (((hwit t ht).1 q₀ hq₀1 hq₀t).2.2.2.1 i j).aestronglyMeasurable
      · filter_upwards [eventually_gt_atTop 0] with t ht
        rw [hXdef]; exact (hest' t ht).1 i j
  /- (e) uniform convergence `w_t → Ṽ` on `Ω̄` (Sobolev imbedding) -/
  obtain ⟨Cs, hCs⟩ :=
    EigenfunctionLimit.exists_sup_bound hN hC2 hΩo hΩb (q := (N : ℝ) + 3) (by linarith)
  have hsup : ∀ t, 0 < t → ∀ x ∈ closure Ω, |(∫ s in t..t + 1, u (x, s)) - Vt x| ≤
      Cs * (ParabolicEmbedding.w21Norm (volume.restrict Ω) ((N : ℝ) + 3)
        (fun x => (((∫ s in t..t + 1, u (x, s)) - Vt x : ℝ) : ℂ)) 0
        (fun i x => ((Dw' t i x - Gt i x : ℝ) : ℂ))
        (fun i j x => ((D2w' t i j x - D2V i j x : ℝ) : ℂ))).toReal := by
    intro t ht
    have hWt := (hwit t ht).1 q₀ hq₀1 hq₀t
    have hWd : HasW2pWeakDerivs Ω (ENNReal.ofReal ((N : ℝ) + 3))
        (fun x => (∫ s in t..t + 1, u (x, s)) - Vt x) (fun i x => Dw' t i x - Gt i x)
        (fun i j x => D2w' t i j x - D2V i j x) := by
      refine PrincipalEigen.HasW2pWeakDerivs.congr_ae (StrongMax.HasW2pWeakDerivs.add hWt
        (StrongMax.HasW2pWeakDerivs.const_mul hWVt (-1))) (Eventually.of_forall fun x => ?_)
        (fun i => Eventually.of_forall fun x => ?_)
        (fun i j => Eventually.of_forall fun x => ?_) <;> simp [sub_eq_add_neg]
    have hcl : ContinuousOn (fun x => (∫ s in t..t + 1, u (x, s)) - Vt x) (closure Ω) :=
      (hwc t ht).sub hVtc
    exact PrincipalEigen.abs_le_on_closure hcl ((hCs _ _ _ hWd (hcl.mono subset_closure)
      fun i => (((hwit t ht).2.1 i).sub (hGtc i)).mono subset_closure).1)
  have hBt : Tendsto (fun t => Cs * (ParabolicEmbedding.w21Norm (volume.restrict Ω)
      ((N : ℝ) + 3) (fun x => (((∫ s in t..t + 1, u (x, s)) - Vt x : ℝ) : ℂ)) 0
      (fun i x => ((Dw' t i x - Gt i x : ℝ) : ℂ))
      (fun i j x => ((D2w' t i j x - D2V i j x : ℝ) : ℂ))).toReal) atTop (𝓝 0) := by
    have h := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW).const_mul (Cs : ℝ)
    rw [ENNReal.toReal_zero, mul_zero] at h
    exact h
  have hwU : TendstoUniformlyOn (fun t x => ∫ s in t..t + 1, u (x, s)) Vt atTop (closure Ω) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [hBt.eventually (gt_mem_nhds hε), eventually_gt_atTop 0] with t ht ht0 x hx
    rw [Real.dist_eq, abs_sub_comm]
    exact (hsup t ht0 x hx).trans_lt ht
  have heq : EqOn uinf Vt (closure Ω) := fun x hx =>
    tendsto_nhds_unique (hwlim x hx) (hwU.tendsto_at hx)
  /- (f) the equation for `u_∞` -/
  have hgradeq : ∀ x ∈ Ω, gradient uinf x = WithLp.toLp 2 (fun i => Gt i x) := by
    intro x hx
    have hev : uinf =ᶠ[𝓝 x] Vt :=
      Filter.mem_of_superset (hΩo.mem_nhds hx) fun y hy => heq (subset_closure hy)
    have hg : gradient uinf x = gradient Vt x := by rw [gradient, gradient, hev.fderiv_eq]
    rw [hg]
    ext i
    rw [gradient_apply_single, hVtd x hx i]
  obtain ⟨Ht, hHt⟩ : ∃ Ht : E → ℝ, Ht = fun x => f x (Vt x) (WithLp.toLp 2 (fun i => Gt i x)) :=
    ⟨_, rfl⟩
  have hGcc : ContinuousOn (fun x => (WithLp.toLp 2 (fun i => Gt i x) : E)) (closure Ω) :=
    (PiLp.continuous_toLp 2 _).comp_continuousOn (continuousOn_pi.2 hGtc)
  have hHtc : ContinuousOn Ht (closure Ω) := by
    rw [hHt]
    exact hf_cont.comp (continuousOn_id.prodMk (hVtc.prodMk hGcc)) fun x hx => ⟨hx, mem_univ _⟩
  have hHHt : ∀ x ∈ Ω, H x = Ht x := fun x hx => by
    rw [hH, hHt]
    simp only
    rw [hgradeq x hx, heq (subset_closure hx)]
  obtain ⟨z, Dz, D2z, v, hz, hv, hzv⟩ :=
    hS3 lam hl3 (fun x => Ht x + lam * Vt x) (hHtc.add (continuousOn_const.mul hVtc))
  have hz' : PrincipalEigen.IsObliqueW2pSolution q₀ Ω a b c p p0 lam z Dz D2z Fd := by
    obtain ⟨hK, he, hbc⟩ := hz
    refine ⟨hK, ?_, hbc⟩
    filter_upwards [he, ae_restrict_mem hΩm] with x h1 hx
    rw [h1, hFd]
    simp only
    rw [hHHt x hx, heq (subset_closure hx)]
  have hzV := (hS2 lam hl2).2 V DV D2V z Dz D2z Fd hFdm hV hz'
  have hvVt : v =ᵐ[volume.restrict Ω] Vt := hzv.symm.trans (hzV.trans hVtae.symm)
  have hvΩ : EqOn v Vt Ω :=
    Measure.eqOn_open_of_ae_eq hvVt hΩo (hv.1.mono subset_closure) (hVtc.mono subset_closure)
  have hvcl : EqOn v Vt (closure Ω) := hvΩ.of_subset_closure hv.1 hVtc subset_closure subset_rfl
  have hvu : EqOn v uinf (closure Ω) := fun x hx => (hvcl hx).trans (heq hx).symm
  have hv' : IsObliqueStrongSolution Ω a b (fun x => c x - lam) p p0 uinf
      (fun x => f x (uinf x) (gradient uinf x) + lam * uinf x) := by
    refine IsObliqueStrongSolution.congr_closure hΩm hv hvu ?_
    filter_upwards [ae_restrict_mem hΩm] with x hx
    show Ht x + lam * Vt x = f x (uinf x) (gradient uinf x) + lam * uinf x
    rw [← hHHt x hx, hH]
    simp only
    rw [heq (subset_closure hx)]
  exact ⟨uinf, hVtc.congr heq, tendstoUniformlyOn_of_average hsand (hwU.congr_right heq.symm),
    fun x hx => (hA x hx).1, (PrincipalEigen.isObliqueStrongSolution_sub_const_iff lam).2 hv'⟩

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
