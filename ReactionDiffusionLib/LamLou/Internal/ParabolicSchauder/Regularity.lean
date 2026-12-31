/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Basic
public import ReactionDiffusionLib.LamLou.Ch01.IsC21On
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Mollify
import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Scaled
import ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.Limit
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.C21Mul
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interior `C^{2,1}` regularity of very weak solutions of `Θ_t − dΔΘ = f` (internal)

Let `U ⊆ ℝ^N × ℝ` be open, `d > 0`, and let `Θ`, `f` be continuous on `U`, with `f` Hölder
continuous near every point of `U`. If `Θ` is a very weak solution of `Θ_t − dΔΘ = f` in `U`
(`IsLocVeryWeakHeat`), then `Θ ∈ C^{2,1}(U)` and `Θ_t − dΔΘ = f` holds pointwise in `U`.

Route: near a point `X₀ ∈ U`, mollify (`exists_mollified`): smooth `θ_n → Θ` with
`∂_t θ_n − dΔθ_n = F_n → f` uniformly, and the `F_n` uniformly Hölder. The interior parabolic
Schauder estimate (`exists_schauder_top`, scaled from PaperLib's
`linear_parabolic_schauder_interior`, after Ladyzhenskaya–Solonnikov–Ural'ceva, Ch. IV),
applied to `θ_n − θ_m` on small backward cylinders, together with the interpolation
`min(a, b) ≤ √a √b` for the Hölder seminorm of `F_n − F_m`, shows that `∂_t θ_n`, `D_x θ_n`,
`D_x² θ_n` are uniformly Cauchy near `X₀`; the uniform limits give `C^{2,1}`
(`isC21On_of_tendstoUniformlyOn`), the equation passes to the limit, and `C^{2,1}` is local
(`isC21On_of_local`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder.isC21On_of_isLocVeryWeakHeat`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

open Metric Set Filter Topology
open scoped NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

namespace Regularity

/-- Very weak solutions restrict to open subsets. -/
theorem isLocVeryWeakHeat_mono {d : ℝ} {U V : Set (E × ℝ)} {Θ f : E × ℝ → ℝ}
    (h : IsLocVeryWeakHeat d U Θ f) (hV : IsOpen V) (hVU : V ⊆ U) :
    IsLocVeryWeakHeat d V Θ f := by
  intro X hX
  obtain ⟨r, hr, -, hw⟩ := h X (hVU hX)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV X hX
  refine ⟨min r ε, lt_min hr hε, (ball_subset_ball (min_le_right _ _)).trans hεV, ?_⟩
  intro φ hφ hφc hφs
  exact hw φ hφ hφc (hφs.trans (ball_subset_ball (min_le_left _ _)))

/-- Interpolation: a number bounded by `a` and by `b` is bounded by `√a √b`. -/
theorem abs_le_sqrt_mul_sqrt {x a b : ℝ} (ha : |x| ≤ a) (hb : |x| ≤ b) :
    |x| ≤ Real.sqrt a * Real.sqrt b := by
  have ha0 : 0 ≤ a := (abs_nonneg x).trans ha
  rw [← Real.sqrt_mul ha0, ← Real.sqrt_mul_self (abs_nonneg x)]
  exact Real.sqrt_le_sqrt (mul_le_mul ha hb (abs_nonneg x) ha0)

/-- Linearity of the slice derivatives. -/
theorem slice_sub {θ₁ θ₂ : E × ℝ → ℝ} (h₁ : ContDiff ℝ 2 θ₁) (h₂ : ContDiff ℝ 2 θ₂)
    (X : E × ℝ) :
    deriv (fun s => θ₁ (X.1, s) - θ₂ (X.1, s)) X.2 =
        deriv (fun s => θ₁ (X.1, s)) X.2 - deriv (fun s => θ₂ (X.1, s)) X.2 ∧
      fderiv ℝ (fun y => θ₁ (y, X.2) - θ₂ (y, X.2)) X.1 =
        fderiv ℝ (fun y => θ₁ (y, X.2)) X.1 - fderiv ℝ (fun y => θ₂ (y, X.2)) X.1 ∧
      fderiv ℝ (fderiv ℝ (fun y => θ₁ (y, X.2) - θ₂ (y, X.2))) X.1 =
        fderiv ℝ (fderiv ℝ (fun y => θ₁ (y, X.2))) X.1 -
          fderiv ℝ (fderiv ℝ (fun y => θ₂ (y, X.2))) X.1 := by
  have hT : ∀ {θ : E × ℝ → ℝ}, ContDiff ℝ 2 θ → Differentiable ℝ (fun s => θ (X.1, s)) :=
    fun h => (h.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hS : ∀ {θ : E × ℝ → ℝ}, ContDiff ℝ 2 θ → ContDiff ℝ 2 (fun y => θ (y, X.2)) :=
    fun h => h.comp (contDiff_id.prodMk contDiff_const)
  have hS1 : ∀ {θ : E × ℝ → ℝ}, ContDiff ℝ 2 θ →
      Differentiable ℝ (fderiv ℝ (fun y => θ (y, X.2))) := fun h =>
    ((hS h).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hfd : fderiv ℝ (fun y => θ₁ (y, X.2) - θ₂ (y, X.2)) =
      fun y => fderiv ℝ (fun y => θ₁ (y, X.2)) y - fderiv ℝ (fun y => θ₂ (y, X.2)) y := by
    funext y
    exact fderiv_sub ((hS h₁).differentiable (by norm_num) y)
      ((hS h₂).differentiable (by norm_num) y)
  refine ⟨deriv_sub (hT h₁ X.2) (hT h₂ X.2), congrFun hfd X.1, ?_⟩
  rw [hfd]
  exact fderiv_sub (hS1 h₁ X.1) (hS1 h₂ X.1)

/-- Points of a backward cylinder of radius `ρ ≤ 1` lie within `ρ` of its top centre. -/
private theorem dist_le_of_mem_cyl {Y X : E × ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hX : X ∈ cyl Y ρ) : dist X Y ≤ ρ := by
  obtain ⟨h1, h2, h3⟩ := hX
  rw [Prod.dist_eq, max_le_iff]
  refine ⟨h1, ?_⟩
  rw [Real.dist_eq, abs_le]
  constructor <;> nlinarith

end Regularity

open Regularity in
/-- The core of the regularity theorem: smooth approximate solutions with uniformly converging
data and uniformly Hölder sources on `B(X₀, 2r)` have a `C^{2,1}` limit on `B(X₀, r)` solving
the equation pointwise. -/
theorem isC21On_of_mollified {d : ℝ} (hd : 0 < d) {X₀ : E × ℝ} {r : ℝ} (hr : 0 < r)
    {Θ f : E × ℝ → ℝ} {θ F : ℕ → E × ℝ → ℝ} (hθ : ∀ n, ContDiff ℝ ∞ (θ n))
    (heq : ∀ n, ∀ X ∈ ball X₀ (2 * r), deriv (fun s => θ n (X.1, s)) X.2 -
      d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => θ n (y, X.2))) X.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = F n X)
    (hθΘ : TendstoUniformlyOn θ Θ atTop (ball X₀ (2 * r)))
    (hFf : TendstoUniformlyOn F f atTop (ball X₀ (2 * r)))
    {K α : ℝ≥0} (hα : 0 < α) (hH : ∀ n, HolderOnWith K α (F n) (ball X₀ (2 * r))) :
    ReactionDiffusionLib.LamLou.IsC21On (ball X₀ r) Θ ∧ ∀ X ∈ ball X₀ r,
      deriv (fun s => Θ (X.1, s)) X.2 -
        d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => Θ (y, X.2))) X.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f X := by
  have hθ2 : ∀ n, ContDiff ℝ 2 (θ n) := fun n => contDiff_infty.1 (hθ n) 2
  have hθ3 : ∀ n, ContDiff ℝ 3 (θ n) := fun n => contDiff_infty.1 (hθ n) 3
  set V := ball X₀ r with hV
  have hVB : V ⊆ ball X₀ (2 * r) := ball_subset_ball (by linarith)
  -- exponents and radius
  set α' : ℝ := min (α : ℝ) 1 with hα'
  have hα'0 : 0 < α' := lt_min (by exact_mod_cast hα) one_pos
  set β : ℝ := α' / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ1 : β < 1 := by
    have : α' ≤ 1 := min_le_right _ _
    rw [hβ]; linarith
  set ρ : ℝ := min (1 / 2) (r / 2) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ12 : ρ ≤ 1 / 2 := min_le_left _ _
  have hρ1 : ρ ≤ 1 := by linarith
  have hρr : ρ ≤ r / 2 := min_le_right _ _
  -- cylinders over `V` lie in `B(X₀, 2r)` and have diameter `≤ 1`
  have hcylB : ∀ Y ∈ V, cyl Y ρ ⊆ ball X₀ (2 * r) := by
    intro Y hY X hX
    rw [mem_ball] at hY ⊢
    have := dist_le_of_mem_cyl hρ0.le hρ1 hX
    linarith [dist_triangle X Y X₀]
  have hcyl1 : ∀ Y : E × ℝ, ∀ X ∈ cyl Y ρ, ∀ X' ∈ cyl Y ρ, dist X X' ≤ 1 := by
    intro Y X hX X' hX'
    have h1 := dist_le_of_mem_cyl hρ0.le hρ1 hX
    have h2 := dist_le_of_mem_cyl hρ0.le hρ1 hX'
    linarith [dist_triangle_right X X' Y]
  obtain ⟨C, hC0, hS⟩ := exists_schauder_top (N := N) hd hβ0 hβ1 hρ0 hρ1
  -- the key estimate
  have key : ∀ ε > (0 : ℝ), ∃ M : ℕ, ∀ m ≥ M, ∀ n ≥ M, ∀ Y ∈ V,
      ‖fderiv ℝ (fun y => θ m (y, Y.2)) Y.1 - fderiv ℝ (fun y => θ n (y, Y.2)) Y.1‖ < ε ∧
      ‖fderiv ℝ (fderiv ℝ (fun y => θ m (y, Y.2))) Y.1 -
        fderiv ℝ (fderiv ℝ (fun y => θ n (y, Y.2))) Y.1‖ < ε ∧
      |deriv (fun s => θ m (Y.1, s)) Y.2 - deriv (fun s => θ n (Y.1, s)) Y.2| < ε := by
    intro ε hε
    set g : ℝ → ℝ := fun η => C * (η + η + Real.sqrt (2 * η) * Real.sqrt (2 * K)) with hg
    have hgc : Continuous g := by fun_prop
    have hg0 : g 0 = 0 := by simp [hg]
    obtain ⟨δ, hδ, hδg⟩ := Metric.continuous_iff.1 hgc 0 ε hε
    set η := δ / 2 with hη
    have hη0 : 0 < η := by positivity
    have hgη : g η < ε := by
      have := hδg η (by rw [Real.dist_eq, sub_zero, abs_of_pos hη0]; linarith)
      rwa [hg0, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
    obtain ⟨M₁, hM₁⟩ := Metric.uniformCauchySeqOn_iff.1 hθΘ.uniformCauchySeqOn η hη0
    obtain ⟨M₂, hM₂⟩ := Metric.uniformCauchySeqOn_iff.1 hFf.uniformCauchySeqOn η hη0
    refine ⟨max M₁ M₂, fun m hm n hn Y hY => ?_⟩
    have hm₁ : m ≥ M₁ := le_of_max_le_left hm
    have hm₂ : m ≥ M₂ := le_of_max_le_right hm
    have hn₁ : n ≥ M₁ := le_of_max_le_left hn
    have hn₂ : n ≥ M₂ := le_of_max_le_right hn
    have hcyl := hcylB Y hY
    have hu : ContDiff ℝ 3 (fun X => θ m X - θ n X) := (hθ3 m).sub (hθ3 n)
    have hequ : ∀ X ∈ cyl Y ρ, deriv (fun s => θ m (X.1, s) - θ n (X.1, s)) X.2 -
        d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => θ m (y, X.2) - θ n (y, X.2))) X.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = F m X - F n X := by
      intro X hX
      obtain ⟨h1, -, h3⟩ := slice_sub (hθ2 m) (hθ2 n) X
      rw [h1, h3]
      simp only [sub_apply, Finset.sum_sub_distrib]
      rw [← heq m X (hcyl hX), ← heq n X (hcyl hX)]
      ring
    have hbu : ∀ X ∈ cyl Y ρ, |θ m X - θ n X| ≤ η := fun X hX =>
      (hM₁ m hm₁ n hn₁ X (hcyl hX)).le
    have hbF : ∀ X ∈ cyl Y ρ, |F m X - F n X| ≤ η := fun X hX =>
      (hM₂ m hm₂ n hn₂ X (hcyl hX)).le
    have hHF : ∀ X ∈ cyl Y ρ, ∀ X' ∈ cyl Y ρ, |(F m X - F n X) - (F m X' - F n X')| ≤
        Real.sqrt (2 * η) * Real.sqrt (2 * K) * dist X X' ^ β := by
      intro X hX X' hX'
      have hd0 := dist_nonneg (x := X) (y := X')
      have hd1 := hcyl1 Y X hX X' hX'
      have hpow : dist X X' ^ (α : ℝ) ≤ dist X X' ^ α' :=
        Real.rpow_le_rpow_of_exponent_ge' hd0 hd1 hα'0.le (min_le_left _ _)
      have hA : |(F m X - F n X) - (F m X' - F n X')| ≤ 2 * η := by
        have := abs_sub (F m X - F n X) (F m X' - F n X')
        linarith [hbF X hX, hbF X' hX']
      have hB : |(F m X - F n X) - (F m X' - F n X')| ≤ 2 * K * dist X X' ^ α' := by
        have e1 := (hH m).dist_le (hcyl hX) (hcyl hX')
        have e2 := (hH n).dist_le (hcyl hX) (hcyl hX')
        rw [Real.dist_eq] at e1 e2
        have : |(F m X - F n X) - (F m X' - F n X')| ≤
            |F m X - F m X'| + |F n X - F n X'| := by
          rw [show (F m X - F n X) - (F m X' - F n X') =
            (F m X - F m X') - (F n X - F n X') by ring]
          exact abs_sub _ _
        have hK : (0 : ℝ) ≤ K := K.coe_nonneg
        nlinarith [mul_le_mul_of_nonneg_left hpow hK]
      refine (abs_le_sqrt_mul_sqrt hA hB).trans (le_of_eq ?_)
      rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * K by positivity) (dist X X' ^ α'),
        Real.sqrt_eq_rpow (dist X X' ^ α'), ← Real.rpow_mul hd0, hβ]
      ring_nf
    obtain ⟨s1, s2, s3⟩ := hS (fun X => θ m X - θ n X) (fun X => F m X - F n X) Y η η
      (Real.sqrt (2 * η) * Real.sqrt (2 * K)) hη0.le hη0.le (by positivity) hu hequ hbu hbF hHF
    obtain ⟨t1, t2, t3⟩ := slice_sub (hθ2 m) (hθ2 n) Y
    rw [t2] at s1
    rw [t3] at s2
    rw [t1] at s3
    exact ⟨s1.trans_lt hgη, s2.trans_lt hgη, s3.trans_lt hgη⟩
  -- uniform Cauchy sequences and their limits
  have cG : UniformCauchySeqOn (fun n X => fderiv ℝ (fun y => θ n (y, X.2)) X.1) atTop V := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := key ε hε
    exact ⟨M, fun m hm n hn Y hY => by rw [dist_eq_norm]; exact (hM m hm n hn Y hY).1⟩
  have cH : UniformCauchySeqOn (fun (n : ℕ) (X : E × ℝ) =>
      fderiv ℝ (fderiv ℝ (fun y => θ n (y, X.2))) X.1) atTop V := by
    refine (Metric.uniformCauchySeqOn_iff (α := E →L[ℝ] E →L[ℝ] ℝ)).2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := key ε hε
    exact ⟨M, fun m hm n hn Y hY =>
      (dist_eq_norm (fderiv ℝ (fderiv ℝ (fun y => θ m (y, Y.2))) Y.1) _).trans_lt
        (hM m hm n hn Y hY).2.1⟩
  have ct : UniformCauchySeqOn (fun n X => deriv (fun s => θ n (X.1, s)) X.2) atTop V := by
    refine Metric.uniformCauchySeqOn_iff.2 fun ε hε => ?_
    obtain ⟨M, hM⟩ := key ε hε
    exact ⟨M, fun m hm n hn Y hY => by rw [Real.dist_eq]; exact (hM m hm n hn Y hY).2.2⟩
  obtain ⟨G, hG⟩ := exists_tendstoUniformlyOn_of_uniformCauchySeqOn cG
  obtain ⟨H, hHl⟩ := exists_tendstoUniformlyOn_of_uniformCauchySeqOn cH
  obtain ⟨gt, hgt⟩ := exists_tendstoUniformlyOn_of_uniformCauchySeqOn ct
  obtain ⟨hC21, hid⟩ := isC21On_of_tendstoUniformlyOn isOpen_ball hθ2
    (fun X hX => hθΘ.tendsto_at (hVB hX)) hgt hG hHl
  refine ⟨hC21, fun X hX => ?_⟩
  obtain ⟨i1, -, i3⟩ := hid X hX
  rw [i1, i3]
  refine tendsto_nhds_unique ?_ (hFf.tendsto_at (hVB hX))
  have hev : ∀ L : E →L[ℝ] E →L[ℝ] ℝ, ∀ i : Fin N,
      Continuous fun L' : E →L[ℝ] E →L[ℝ] ℝ =>
        L' (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := fun _ i =>
    (continuous_eval_const _).comp (continuous_eval_const _)
  have hlim : Tendsto (fun n => deriv (fun s => θ n (X.1, s)) X.2 -
      d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => θ n (y, X.2))) X.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) atTop
      (𝓝 (gt X - d * ∑ i, H X (EuclideanSpace.single i 1) (EuclideanSpace.single i 1))) :=
    (hgt.tendsto_at hX).sub (tendsto_const_nhds.mul (tendsto_finsetSum _ fun i _ =>
      ((hev (H X) i).tendsto _).comp (hHl.tendsto_at hX)))
  exact hlim.congr fun n => heq n X (hVB hX)

open Regularity in
/-- The local regularity statement near one point `X₀ ∈ U`. -/
theorem exists_ball_isC21On_of_isLocVeryWeakHeat {U : Set (E × ℝ)} (hU : IsOpen U) {d : ℝ}
    (hd : 0 < d) {Θ f : E × ℝ → ℝ} (hΘ : ContinuousOn Θ U) (hf : ContinuousOn f U)
    (hfh : ∀ X ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ K α : NNReal, 0 < α ∧ HolderOnWith K α f (ball X r))
    (hvw : IsLocVeryWeakHeat d U Θ f) {X₀ : E × ℝ} (hX₀ : X₀ ∈ U) :
    ∃ r : ℝ, 0 < r ∧ ReactionDiffusionLib.LamLou.IsC21On (ball X₀ r) Θ ∧ ∀ X ∈ ball X₀ r,
      deriv (fun s => Θ (X.1, s)) X.2 -
        d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => Θ (y, X.2))) X.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f X := by
  obtain ⟨r', hr', K, α, hα, hfH⟩ := hfh X₀ hX₀
  set U' := U ∩ ball X₀ r' with hU'
  have hU'o : IsOpen U' := hU.inter isOpen_ball
  have hX₀' : X₀ ∈ U' := ⟨hX₀, mem_ball_self hr'⟩
  obtain ⟨r, hr, hrU, θ, F, hθ, heq, hθΘ, hFf, hHol⟩ :=
    exists_mollified hU'o (hΘ.mono inter_subset_left) (hf.mono inter_subset_left)
      (isLocVeryWeakHeat_mono hvw hU'o inter_subset_left) hX₀'
  have hf4 : HolderOnWith K α f (ball X₀ (4 * r)) :=
    hfH.mono (hrU.trans inter_subset_right)
  exact ⟨r, hr, isC21On_of_mollified hd hr hθ heq hθΘ hFf hα (hHol K α hf4)⟩

/-- **Interior `C^{2,1}` regularity for the heat equation with locally Hölder source.** Let
`U ⊆ ℝ^N × ℝ` be open, `d > 0`, `Θ` and `f` continuous on `U`, `f` Hölder continuous on a ball
around every point of `U`, and `Θ` a very weak solution of `Θ_t − dΔΘ = f` in `U`. Then
`Θ ∈ C^{2,1}(U)` and `Θ_t − dΔΘ = f` holds at every point of `U`. Proof: mollification, the
interior parabolic Schauder estimate (Ladyzhenskaya–Solonnikov–Ural'ceva, Ch. IV; PaperLib's
`linear_parabolic_schauder_interior`) and uniform limits. -/
theorem isC21On_of_isLocVeryWeakHeat {U : Set (E × ℝ)} (hU : IsOpen U) {d : ℝ} (hd : 0 < d)
    {Θ f : E × ℝ → ℝ} (hΘ : ContinuousOn Θ U) (hf : ContinuousOn f U)
    (hfh : ∀ X ∈ U, ∃ r : ℝ, 0 < r ∧ ∃ K α : NNReal, 0 < α ∧
      HolderOnWith K α f (Metric.ball X r))
    (hvw : IsLocVeryWeakHeat d U Θ f) :
    ReactionDiffusionLib.LamLou.IsC21On U Θ ∧ ∀ X ∈ U, deriv (fun s => Θ (X.1, s)) X.2 -
      d * ∑ i, fderiv ℝ (fderiv ℝ (fun y => Θ (y, X.2))) X.1
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) = f X := by
  have hloc := fun X (hX : X ∈ U) =>
    exists_ball_isC21On_of_isLocVeryWeakHeat hU hd hΘ hf hfh hvw hX
  refine ⟨Ch01Lim.isC21On_of_local hU fun X hX => ?_, fun X hX => ?_⟩
  · obtain ⟨r, hr, hC, -⟩ := hloc X hX
    exact ⟨ball X r, mem_ball_self hr, Θ, hC, fun _ _ => rfl⟩
  · obtain ⟨r, hr, -, he⟩ := hloc X hX
    exact he X (mem_ball_self hr)

end ReactionDiffusionLib.LamLou.Internal.ParabolicSchauder

end
