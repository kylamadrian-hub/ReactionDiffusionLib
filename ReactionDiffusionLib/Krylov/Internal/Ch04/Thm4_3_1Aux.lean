/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Approx
public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1Avg
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Auxiliary objects for the proof of Theorem 4.3.1

Krylov, GSM 96, proof of Theorem 4.3.1 (p. 105): the cut-off `ζ` ("`ζ = 1` on `Q_{νr/2}` and
`ζ = 0` outside `(−ν²r², ν²r²) × B_{νr}`", here `ζ = 0` for `t ≥ ν²r²` or `|x| ≥ νr`, with
`ζ = 1` on `[0, ν²r²/4] × B̄_{3νr/4}`), the mollifiers `ρ` in `x`, and algebraic identities for
the mollified limits.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {d : ℕ}

/-- A continuous function lies in `L_2(Q_ρ)`. -/
theorem memLp_cylQ_of_continuous {g : ℝ × (Fin d → ℝ) → ℂ} (hg : Continuous g) (ρ : ℝ) :
    MemLp g 2 (volume.restrict (cylQ d ρ)) := by
  have hK : IsCompact (Icc (0 : ℝ) (ρ ^ 2) ×ˢ Metric.closedBall (0 : Fin d → ℝ) ρ) :=
    isCompact_Icc.prod (isCompact_closedBall _ _)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine MemLp.of_bound hg.aestronglyMeasurable C ?_
  refine (ae_restrict_iff' (measurableSet_cylQ ρ)).2 (Eventually.of_forall fun z hz => hC z ?_)
  exact ⟨Ioo_subset_Icc_self hz.1, eBall_subset_closedBall ρ hz.2⟩

theorem HessL2.of_continuous {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i j, Continuous (F i j)) (ρ : ℝ) : HessL2 ρ F :=
  fun i j => memLp_cylQ_of_continuous (hF i j) ρ

theorem norm_xconv_le_of_bound {ρ : (Fin d → ℝ) → ℝ} (hρ : IsTestX ρ) (hρ0 : ∀ y, 0 ≤ ρ y)
    (hρ1 : ∫ y, ρ y = 1) {G : ℝ × (Fin d → ℝ) → ℂ} {C : ℝ} (hC : ∀ z, ‖G z‖ ≤ C)
    (z : ℝ × (Fin d → ℝ)) : ‖xconv ρ G z‖ ≤ C := by
  calc ‖xconv ρ G z‖ ≤ ∫ y, ρ y * C := by
        refine norm_integral_le_of_norm_le (hρ.integrable.mul_const C)
          (Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_of_nonneg (hρ0 y)]
        exact mul_le_mul_of_nonneg_left (hC _) (hρ0 y)
    _ = C := by rw [integral_mul_const, hρ1, one_mul]

/-- Mollifiers in `x`. -/
theorem exists_mollifier {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : (Fin d → ℝ) → ℝ, IsTestX ρ ∧ (∀ y, 0 ≤ ρ y) ∧ ∫ y, ρ y = 1 ∧
      ∀ y, ρ y ≠ 0 → ‖y‖ < δ := by
  let b : ContDiffBump (0 : Fin d → ℝ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  refine ⟨b.normed volume, ⟨b.contDiff_normed, b.hasCompactSupport_normed⟩, b.nonneg_normed,
    b.integral_normed, fun y hy => ?_⟩
  have : y ∈ Function.support (b.normed volume) := hy
  rw [b.support_normed_eq, Metric.mem_ball, dist_zero_right] at this
  exact this

/-! ### Linearity of approximating sequences -/

theorem dXXc_sub {F G : ℝ × (Fin d → ℝ) → ℂ} (hF : IsTestC F) (hG : IsTestC G) (i j : Fin d) :
    dXXcF (F - G) i j = dXXcF F i j - dXXcF G i j := by
  change dd (dirX j) (dd (dirX i) (F - G)) = dd (dirX j) (dd (dirX i) F) - dd (dirX j)
    (dd (dirX i) G)
  rw [dd_sub' hF.differentiable hG.differentiable,
    dd_sub' (hF.ddir _).differentiable (hG.ddir _).differentiable]

theorem heatA_sub (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (μ : ℝ) {F G : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (hG : IsTestC G) : heatA a μ (F - G) = heatA a μ F - heatA a μ G := by
  funext z
  have h1 := congrFun (dd_sub' hF.differentiable hG.differentiable dirT) z
  have h2 : dXXcF (F - G) = dXXcF F - dXXcF G := by
    funext i j; exact dXXc_sub hF hG i j
  simp only [heatA, Pi.sub_apply, h1, h2, modelOp_sub]
  ring

theorem IsAppSeq.const_sub {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    {S : ℝ × (Fin d → ℝ) → ℂ} {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφ : IsAppSeq a μ S φ)
    {U : ℝ × (Fin d → ℝ) → ℂ} (hU : IsTestC U) :
    IsAppSeq a μ (heatA a μ U - S) fun n => U - φ n := by
  refine ⟨fun n => hU.sub (hφ.test n), fun ε hε => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := hφ.cauchy ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    have e1 : (U - φ n) - (U - φ m) = -(φ n - φ m) := by abel
    have e2 : dd dirT (U - φ n) - dd dirT (U - φ m) = -(dd dirT (φ n) - dd dirT (φ m)) := by
      rw [dd_sub' hU.differentiable (hφ.test n).differentiable,
        dd_sub' hU.differentiable (hφ.test m).differentiable]
      abel
    rw [e1, e2, eLpNorm_neg, eLpNorm_neg]
    exact hN m hm n hn
  · have e : ∀ n, heatA a μ (U - φ n) - (heatA a μ U - S) = -(heatA a μ (φ n) - S) := by
      intro n; rw [heatA_sub a μ hU (hφ.test n)]; abel
    simp_rw [e, eLpNorm_neg]
    exact hφ.src

theorem IsAppSeq.limX_const_sub {a : ℝ → Matrix (Fin d) (Fin d) ℝ} {μ : ℝ}
    {S : ℝ × (Fin d → ℝ) → ℂ} {φ : ℕ → ℝ × (Fin d → ℝ) → ℂ} (hφ : IsAppSeq a μ S φ)
    {U : ℝ × (Fin d → ℝ) → ℂ} (hU : IsTestC U) {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ)
    (z : ℝ × (Fin d → ℝ)) :
    limX (fun n => U - φ n) ψ z = xconv ψ U z - limX φ ψ z := by
  have h1 := ((hφ.const_sub hU).tendstoUniformly hψ).tendsto_at z
  have h2 := ((hφ.tendstoUniformly hψ).tendsto_at z).const_sub (xconv ψ U z)
  refine tendsto_nhds_unique h1 (h2.congr fun n => ?_)
  rw [xconv_sub hψ hU (hφ.test n)]

/-- `ψ *_x D_j D_i F = (D_j D_i ψ) *_x F`. -/
theorem xconv_dXXc {ψ : (Fin d → ℝ) → ℝ} (hψ : IsTestX ψ) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : IsTestC F) (i j : Fin d) :
    xconv ψ (dXXcF F j i) = xconv (pdX j (pdX i ψ)) F := by
  change xconv ψ (dd (dirX i) (dd (dirX j) F)) = _
  rw [← dd_xconv hψ (hF.ddir _), dd_dirX_xconv hψ (hF.ddir _), ← dd_xconv (hψ.pdX i) hF,
    dd_dirX_xconv (hψ.pdX i) hF]

/-- `D_j D_i (g(t) F) = g(t) D_j D_i F`. -/
theorem dXXc_mul_time {g : ℝ → ℂ} (hg : Differentiable ℝ g) {F : ℝ × (Fin d → ℝ) → ℂ}
    (hF : ContDiff ℝ ∞ F) (i j : Fin d) :
    dXXcF (fun w => g w.1 * F w) i j = fun w => g w.1 * dXXcF F i j w := by
  have hFd := differentiable_of_smooth hF
  have hx : dd (dirX i) (fun w => g w.1 * F w) = fun w => g w.1 * dd (dirX i) F w := by
    funext w; rw [dd_mul_time hg hFd]; simp [dirX]
  funext w
  change dd (dirX j) (dd (dirX i) fun w => g w.1 * F w) w = _
  rw [hx, dd_mul_time hg (differentiable_of_smooth (contDiff_dd hF _))]
  simp only [dirX, zero_smul, zero_mul, zero_add]
  rfl

/-- `xconv` of `g(t) F`. -/
theorem xconv_mul_time' (ψ : (Fin d → ℝ) → ℝ) (c : ℝ → ℂ) (F : ℝ × (Fin d → ℝ) → ℂ) :
    xconv ψ (fun w => c w.1 * F w) = fun z => c z.1 * xconv ψ F z :=
  funext fun z => xconv_mul_time ψ c F z

theorem differentiable_expC (c : ℝ) : Differentiable ℝ fun t : ℝ => (Real.exp (c * t) : ℂ) :=
  fun t => (((Real.differentiable_exp.comp (differentiable_id.const_mul c)) t
    ).hasDerivAt.ofReal_comp).differentiableAt

theorem contDiff_expC (c : ℝ) : ContDiff ℝ ∞ fun t : ℝ => (Real.exp (c * t) : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-! ### The cut-off `ζ` -/

/-- `ζ(t, x) = cut(R²/4, R², t) · radCut(3R/4, R, x)`. -/
noncomputable def zetaCut (R : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  cut (R ^ 2 / 4) (R ^ 2) z.1 * radCut (3 * R / 4) R z.2

theorem contDiff_zetaCut (R : ℝ) : ContDiff ℝ ∞ (zetaCut (d := d) R) :=
  ((contDiff_cut _ _).comp contDiff_fst).mul ((contDiff_radCut _ _).comp contDiff_snd)

theorem zetaCut_nonneg (R : ℝ) (z : ℝ × (Fin d → ℝ)) : 0 ≤ zetaCut R z :=
  mul_nonneg (cut_nonneg _ _ _) (cut_nonneg _ _ _)

theorem zetaCut_le_one (R : ℝ) (z : ℝ × (Fin d → ℝ)) : zetaCut R z ≤ 1 :=
  (mul_le_mul (cut_le_one _ _ _) (cut_le_one _ _ _) (cut_nonneg _ _ _) zero_le_one).trans_eq
    (one_mul 1)

theorem zetaCut_eq_one {R : ℝ} (hR : 0 < R) {z : ℝ × (Fin d → ℝ)} (ht : z.1 ≤ R ^ 2 / 4)
    (hx : ∑ i, z.2 i ^ 2 ≤ (3 * R / 4) ^ 2) : zetaCut R z = 1 := by
  rw [zetaCut, cut_eq_one (by nlinarith) ht, radCut_eq_one (by nlinarith) hx, one_mul]

theorem mem_cylQ_of_zetaCut_ne_zero {R : ℝ} (hR : 0 < R) {z : ℝ × (Fin d → ℝ)} (ht : 0 < z.1)
    (hz : zetaCut R z ≠ 0) : z ∈ cylQ d R := by
  refine ⟨⟨ht, ?_⟩, ?_⟩
  · by_contra h
    exact hz (by rw [zetaCut, cut_eq_zero (by nlinarith) (not_lt.1 h), zero_mul])
  · rw [mem_eBall_iff hR.le]
    by_contra h
    exact hz (by rw [zetaCut, radCut_eq_zero (by nlinarith) (not_lt.1 h), mul_zero])

theorem sum_sq_sub_le (x y : Fin d → ℝ) :
    ∑ i, (x i - y i) ^ 2 ≤ 2 * ∑ i, x i ^ 2 + 2 * d * ‖y‖ ^ 2 := by
  have h : ∀ i, (x i - y i) ^ 2 ≤ 2 * x i ^ 2 + 2 * ‖y‖ ^ 2 := by
    intro i
    have : |y i| ≤ ‖y‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm y i
    nlinarith [sq_nonneg (x i + y i), abs_nonneg (y i), sq_abs (y i), norm_nonneg y]
  calc ∑ i, (x i - y i) ^ 2 ≤ ∑ i, (2 * x i ^ 2 + 2 * ‖y‖ ^ 2) := Finset.sum_le_sum fun i _ => h i
    _ = 2 * ∑ i, x i ^ 2 + 2 * d * ‖y‖ ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]; simp; ring

end ReactionDiffusionLib.Krylov

end
