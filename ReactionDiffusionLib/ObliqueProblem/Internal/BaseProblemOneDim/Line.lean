/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Interval
public import ReactionDiffusionLib.ObliqueProblem.Internal.BaseProblemOneDim.Components
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.MeanValue

/-!
# The Neumann problem for `u'' - μ u = F` on a bounded open subset of the line

Let `O ⊆ ℝ` be open, `Ō ⊆ [-R₀, R₀]`, and let `O` satisfy `SideCondition O δ N`. On each
component `(a, b)` of `O` take the explicit solution `sol` of `u'' - k² u = F` (`k = √μ`) with
`u'(a) = -g(a)`, `u'(b) = g(b)`; this defines `u = lineSol O k F g` on `Ō`, with derivative
`lineSolDeriv O k F g` continuous on `Ō`. Then `u ∈ C(Ō) ∩ C²(O)`, `-u'(s) N(s) = g(s)` at the
boundary points, and `|u|, |u'|, |u''| ≤ C (M_f + M_φ)` and `[u'']_α ≤ C (M_f + M_φ)` in `O`, for
`|F| ≤ M_f`, `[F]_α ≤ M_f`, `|g| ≤ M_φ`, with `C` depending only on `R₀`, `δ`, `α`, `μ`.

## Main statements

* `ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim.exists_solution_line`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim

open Set Filter Topology Real
open scoped NNReal ContDiff

/-- The solution on `Ō`: on the component `(a, b)` of `x`, the interval solution `sol`. -/
@[expose] def lineSol (O : Set ℝ) (k : ℝ) (F g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sol k F (leftEnd O x) (rightEnd O x) (g (leftEnd O x)) (g (rightEnd O x)) x

/-- The derivative of `lineSol`, continuous on `Ō`. -/
@[expose] def lineSolDeriv (O : Set ℝ) (k : ℝ) (F g : ℝ → ℝ) (x : ℝ) : ℝ :=
  solDeriv k F (leftEnd O x) (rightEnd O x) (g (leftEnd O x)) (g (rightEnd O x)) x

variable {O : Set ℝ} {δ : ℝ} {N : ℝ → ℝ} {k : ℝ} {F g : ℝ → ℝ}

theorem lineSol_eq {a b : ℝ} (h : IsComponent O δ N a b) {y : ℝ} (hy : y ∈ Icc a b) :
    lineSol O k F g y = sol k F a b (g a) (g b) y := by
  obtain ⟨h1, h2⟩ := h.ends y hy
  simp only [lineSol, h1, h2]

theorem lineSolDeriv_eq {a b : ℝ} (h : IsComponent O δ N a b) {y : ℝ} (hy : y ∈ Icc a b) :
    lineSolDeriv O k F g y = solDeriv k F a b (g a) (g b) y := by
  obtain ⟨h1, h2⟩ := h.ends y hy
  simp only [lineSolDeriv, h1, h2]

/-- Points of `Ō` within `δ` of a point of a component lie in that component. -/
theorem IsComponent.mem_Icc_of_lt {a b : ℝ} (h : IsComponent O δ N a b) {x y : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ closure O) (hxy : |y - x| < δ) : y ∈ Icc a b := by
  rw [abs_lt] at hxy
  rcases h.sep y hy with h1 | h1 | h1
  · exact h1
  · linarith [hx.1]
  · linarith [hx.2]

theorem IsComponent.mem_Ioo_of_mem {a b : ℝ} (hO : IsOpen O) (h : IsComponent O δ N a b)
    {x : ℝ} (hx : x ∈ Icc a b) (hxO : x ∈ O) : x ∈ Ioo a b := by
  have ha : a ∉ O := by have := h.left_fr; rw [hO.frontier_eq] at this; exact this.2
  have hb : b ∉ O := by have := h.right_fr; rw [hO.frontier_eq] at this; exact this.2
  exact ⟨lt_of_le_of_ne hx.1 fun h' ↦ ha (h' ▸ hxO), lt_of_le_of_ne hx.2 fun h' ↦ hb (h' ▸ hxO)⟩

/-- `d ≤ D^{1-α} dᵅ` for `0 ≤ d ≤ D` and `α ≤ 1`. -/
theorem le_rpow_mul_rpow' {d D a : ℝ} (hd : 0 ≤ d) (hdD : d ≤ D) (ha1 : a ≤ 1) :
    d ≤ D ^ (1 - a) * d ^ a := by
  rcases hd.eq_or_lt with rfl | hd
  · exact mul_nonneg (Real.rpow_nonneg hdD _) (Real.rpow_nonneg le_rfl _)
  calc d = d ^ (1 - a) * d ^ a := by rw [← Real.rpow_add hd]; simp
    _ ≤ D ^ (1 - a) * d ^ a :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hdD (by linarith))
          (Real.rpow_nonneg hd.le _)

/-- `1 ≤ δ^{-α} dᵅ` for `0 < δ ≤ d`. -/
theorem one_le_inv_rpow_mul_rpow' {d δ a : ℝ} (hδ : 0 < δ) (hδd : δ ≤ d) (ha0 : 0 ≤ a) :
    1 ≤ (δ ^ a)⁻¹ * d ^ a := by
  rw [le_inv_mul_iff₀ (Real.rpow_pos_of_pos hδ a), mul_one]
  exact Real.rpow_le_rpow hδ.le hδd ha0

/-- `C²` regularity from first and second derivatives on an open set of the line. -/
theorem contDiffOn_two_of_hasDerivAt {u D G : ℝ → ℝ} {s : Set ℝ} (hs : IsOpen s)
    (h : ∀ x ∈ s, HasDerivAt u (D x) x ∧ HasDerivAt D (G x) x) (hG : ContinuousOn G s) :
    ContDiffOn ℝ 2 u s ∧ ∀ x ∈ s, deriv u x = D x ∧ iteratedDeriv 2 u x = G x := by
  have hdu : ∀ x ∈ s, deriv u x = D x := fun x hx ↦ (h x hx).1.deriv
  have hdD : ∀ x ∈ s, deriv D x = G x := fun x hx ↦ (h x hx).2.deriv
  have hD1 : ContDiffOn ℝ 1 D s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    refine ⟨fun x hx ↦ (h x hx).2.differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hG.congr fun x hx ↦ hdD x hx
  refine ⟨?_, fun x hx ↦ ⟨hdu x hx, ?_⟩⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hs]
    exact ⟨fun x hx ↦ (h x hx).1.differentiableAt.differentiableWithinAt, by simp,
      hD1.congr fun x hx ↦ hdu x hx⟩
  · have hev : deriv u =ᶠ[𝓝 x] D := by
      filter_upwards [hs.mem_nhds hx] with y hy using hdu y hy
    rw [iteratedDeriv_succ, iteratedDeriv_one, hev.deriv_eq, hdD x hx]

variable (hO : IsOpen O) {R₀ : ℝ} (hR : ∀ y ∈ closure O, |y| ≤ R₀) (hδ : 0 < δ)
  (hside : SideCondition O δ N)
include hO hR hδ hside

theorem exists_isComponent' {x : ℝ} (hx : x ∈ closure O) :
    ∃ a b, IsComponent O δ N a b ∧ x ∈ Icc a b :=
  exists_isComponent hO (fun y hy ↦ hR y (subset_closure hy)) hδ hside hx

omit hO hside in
theorem IsComponent.Icc_subset_Icc {a b : ℝ} (h : IsComponent O δ N a b) :
    Icc a b ⊆ Icc (-R₀) R₀ := fun y hy ↦
  abs_le.1 (hR y (h.Icc_subset_closure hδ hy))

/-- Local derivatives of `lineSol` in `O`. -/
theorem hasDerivAt_lineSol (hk : k ≠ 0) (hF : ContinuousOn F (closure O)) {x : ℝ} (hx : x ∈ O) :
    HasDerivAt (lineSol O k F g) (lineSolDeriv O k F g x) x ∧
      HasDerivAt (lineSolDeriv O k F g) (k ^ 2 * lineSol O k F g x + F x) x := by
  obtain ⟨a, b, h, hxab⟩ := exists_isComponent' hO hR hδ hside (subset_closure hx)
  have hxI := h.mem_Ioo_of_mem hO hxab hx
  have hFab : ContinuousOn F (Icc a b) := hF.mono (h.Icc_subset_closure hδ)
  have hev1 : lineSol O k F g =ᶠ[𝓝 x] sol k F a b (g a) (g b) := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy using lineSol_eq h (Ioo_subset_Icc_self hy)
  have hev2 : lineSolDeriv O k F g =ᶠ[𝓝 x] solDeriv k F a b (g a) (g b) := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy using
      lineSolDeriv_eq h (Ioo_subset_Icc_self hy)
  rw [lineSolDeriv_eq h hxab, lineSol_eq h hxab]
  exact ⟨(hasDerivAt_sol hk hFab _ _ hxI).congr_of_eventuallyEq hev1,
    (hasDerivAt_solDeriv hFab _ _ hxI).congr_of_eventuallyEq hev2⟩

/-- Continuity of `lineSol` and `lineSolDeriv` on `Ō`. -/
theorem continuousOn_lineSol (hF : ContinuousOn F (closure O)) :
    ContinuousOn (lineSol O k F g) (closure O) ∧
      ContinuousOn (lineSolDeriv O k F g) (closure O) := by
  have key : ∀ x ∈ closure O, ∃ a b, IsComponent O δ N a b ∧ x ∈ Icc a b ∧
      closure O ∩ Ioo (x - δ) (x + δ) ⊆ Icc a b := fun x hx ↦ by
    obtain ⟨a, b, h, hxab⟩ := exists_isComponent' hO hR hδ hside hx
    refine ⟨a, b, h, hxab, fun y hy ↦ h.mem_Icc_of_lt hxab hy.1 ?_⟩
    rw [abs_lt]; constructor <;> linarith [hy.2.1, hy.2.2]
  constructor
  · intro x hx
    obtain ⟨a, b, h, hxab, hsub⟩ := key x hx
    have hFab : ContinuousOn F (Icc a b) := hF.mono (h.Icc_subset_closure hδ)
    have hab : a ≤ b := by linarith [h.le]
    rw [← continuousWithinAt_inter (Ioo_mem_nhds (show x - δ < x by linarith)
      (show x < x + δ by linarith))]
    exact (((continuousOn_sol hab hFab (g a) (g b)) x hxab).mono hsub).congr
      (fun y hy ↦ lineSol_eq h (hsub hy)) (lineSol_eq h hxab)
  · intro x hx
    obtain ⟨a, b, h, hxab, hsub⟩ := key x hx
    have hFab : ContinuousOn F (Icc a b) := hF.mono (h.Icc_subset_closure hδ)
    have hab : a ≤ b := by linarith [h.le]
    rw [← continuousWithinAt_inter (Ioo_mem_nhds (show x - δ < x by linarith)
      (show x < x + δ by linarith))]
    exact (((continuousOn_solDeriv hab hFab (g a) (g b)) x hxab).mono hsub).congr
      (fun y hy ↦ lineSolDeriv_eq h (hsub hy)) (lineSolDeriv_eq h hxab)

/-- The boundary condition `-u'(s) N(s) = g(s)`. -/
theorem lineSolDeriv_boundary (hk : 0 < k) {s : ℝ} (hs : s ∈ frontier O) :
    -lineSolDeriv O k F g s * N s = g s := by
  obtain ⟨a, b, h, hsab⟩ := exists_isComponent' hO hR hδ hside (frontier_subset_closure hs)
  have hsO : s ∉ O := by rw [hO.frontier_eq] at hs; exact hs.2
  have hab : a < b := by linarith [h.le]
  rw [lineSolDeriv_eq h hsab]
  rcases hsab.1.eq_or_lt with h1 | h1
  · subst h1
    rw [solDeriv_left hk.ne', h.left_N]
    ring
  rcases hsab.2.eq_or_lt with h2 | h2
  · subst h2
    rw [solDeriv_right hk.ne' hab hk, h.right_N]
    ring
  · exact absurd (h.sub ⟨h1, h2⟩) hsO

/-- Bounds for `lineSol` and `lineSolDeriv` in `O`. -/
theorem abs_lineSol_le (hk : 0 < k) {Mf Mφ : ℝ} (hMφ : 0 ≤ Mφ)
    (hFb : ∀ x ∈ closure O, |F x| ≤ Mf) (hg : ∀ s ∈ frontier O, |g s| ≤ Mφ) {x : ℝ}
    (hx : x ∈ closure O) :
    |lineSol O k F g x| ≤ bnd k R₀ δ * (Mf + Mφ) ∧
      |lineSolDeriv O k F g x| ≤ bnd k R₀ δ * (Mf + Mφ) := by
  obtain ⟨a, b, h, hxab⟩ := exists_isComponent' hO hR hδ hside hx
  have hab : a ≤ b := by linarith [h.le]
  have hRab := h.Icc_subset_Icc hR hδ
  have hFab : ∀ t ∈ Icc a b, |F t| ≤ Mf := fun t ht ↦ hFb t (h.Icc_subset_closure hδ ht)
  have hδab : δ ≤ b - a := by linarith [h.le]
  rw [lineSol_eq h hxab, lineSolDeriv_eq h hxab]
  exact ⟨abs_sol_le hk hab hRab hδ hδab hFab hMφ (hg a h.left_fr) (hg b h.right_fr) hxab,
    abs_solDeriv_le hk hab hRab hδ hδab hFab hMφ (hg a h.left_fr) (hg b h.right_fr) hxab⟩

omit hO hδ hside in
theorem nonneg_R₀ (hne : O.Nonempty) : 0 ≤ R₀ := by
  obtain ⟨x, hx⟩ := hne
  exact (abs_nonneg x).trans (hR x (subset_closure hx))

/-- **The Neumann problem on a bounded open subset of the line.** -/
theorem exists_solution_line (hne : O.Nonempty) {α : ℝ≥0} (hα1 : α ≤ 1) {μ : ℝ} (hμ : 0 < μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {F g : ℝ → ℝ} {Mf Mφ : ℝ}, 0 ≤ Mf → 0 ≤ Mφ →
      ContinuousOn F (closure O) → (∀ x ∈ closure O, |F x| ≤ Mf) →
      (∀ x ∈ O, ∀ y ∈ O, |F x - F y| ≤ Mf * |x - y| ^ (α : ℝ)) →
      (∀ s ∈ frontier O, |g s| ≤ Mφ) →
      ∃ u D : ℝ → ℝ, ContinuousOn u (closure O) ∧ ContinuousOn D (closure O) ∧
        ContDiffOn ℝ 2 u O ∧
        (∀ x ∈ O, deriv u x = D x ∧ iteratedDeriv 2 u x = μ * u x + F x) ∧
        (∀ x ∈ O, |u x| ≤ C * (Mf + Mφ) ∧ |D x| ≤ C * (Mf + Mφ) ∧
          |μ * u x + F x| ≤ C * (Mf + Mφ)) ∧
        (∀ x ∈ O, ∀ y ∈ O, |(μ * u x + F x) - (μ * u y + F y)| ≤
          C * (Mf + Mφ) * |x - y| ^ (α : ℝ)) ∧
        (∀ s ∈ frontier O, -D s * N s = g s) := by
  set k := √μ with hkdef
  have hk : 0 < k := Real.sqrt_pos.2 hμ
  have hk2 : k ^ 2 = μ := Real.sq_sqrt hμ.le
  have hR0 := nonneg_R₀ hR hne
  set B := bnd k R₀ δ
  have hB : 0 < B := bnd_pos hk hR0 hδ
  set Dm : ℝ := 2 * R₀ + 1
  have hDm : 0 < Dm := by positivity
  have ha0 : (0 : ℝ) ≤ α := α.2
  have ha1 : (α : ℝ) ≤ 1 := by exact_mod_cast hα1
  have hP1 : 0 ≤ Dm ^ (1 - (α : ℝ)) := Real.rpow_nonneg hDm.le _
  have hP2 : 0 ≤ (δ ^ (α : ℝ))⁻¹ := inv_nonneg.2 (Real.rpow_nonneg hδ.le _)
  set C : ℝ := B + (μ * B + 1) + μ * B * Dm ^ (1 - (α : ℝ)) + 1 +
    2 * (μ * B + 1) * (δ ^ (α : ℝ))⁻¹
  have hBC : B ≤ C := by
    have : 0 ≤ μ * B := by positivity
    have : 0 ≤ μ * B * Dm ^ (1 - (α : ℝ)) := by positivity
    have : 0 ≤ 2 * (μ * B + 1) * (δ ^ (α : ℝ))⁻¹ := by positivity
    linarith
  refine ⟨C, hB.trans_le hBC, fun {F g Mf Mφ} hMf hMφ hFc hFb hFH hg ↦ ?_⟩
  set S := Mf + Mφ with hS
  have hS0 : 0 ≤ S := by positivity
  have hder := fun x (hx : x ∈ O) ↦ hasDerivAt_lineSol (g := g) hO hR hδ hside hk.ne' hFc hx
  have hbd := fun x (hx : x ∈ closure O) ↦ abs_lineSol_le (g := g) hO hR hδ hside hk hMφ hFb
    hg hx
  have hGc : ContinuousOn (fun x ↦ k ^ 2 * lineSol O k F g x + F x) O :=
    (continuousOn_const.mul ((continuousOn_lineSol (g := g) hO hR hδ hside hFc).1.mono
      subset_closure)).add (hFc.mono subset_closure)
  obtain ⟨hC2, hiter⟩ := contDiffOn_two_of_hasDerivAt hO hder hGc
  have hG : ∀ x ∈ O, |μ * lineSol O k F g x + F x| ≤ (μ * B + 1) * S := fun x hx ↦ by
    have h1 := (hbd x (subset_closure hx)).1
    calc |μ * lineSol O k F g x + F x| ≤ μ * |lineSol O k F g x| + |F x| := by
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_of_pos hμ]
      _ ≤ μ * (B * S) + Mf := by
          gcongr
          exact hFb x (subset_closure hx)
      _ ≤ (μ * B + 1) * S := by nlinarith
  refine ⟨lineSol O k F g, lineSolDeriv O k F g,
    (continuousOn_lineSol hO hR hδ hside hFc).1, (continuousOn_lineSol hO hR hδ hside hFc).2,
    hC2, fun x hx ↦ ?_, fun x hx ↦ ⟨?_, ?_, ?_⟩, fun x hx y hy ↦ ?_,
    fun s hs ↦ lineSolDeriv_boundary hO hR hδ hside hk hs⟩
  · rw [← hk2]; exact hiter x hx
  · exact (hbd x (subset_closure hx)).1.trans (mul_le_mul_of_nonneg_right hBC hS0)
  · exact (hbd x (subset_closure hx)).2.trans (mul_le_mul_of_nonneg_right hBC hS0)
  · refine (hG x hx).trans (mul_le_mul_of_nonneg_right ?_ hS0)
    have : 0 ≤ μ * B * Dm ^ (1 - (α : ℝ)) := by positivity
    have : 0 ≤ 2 * (μ * B + 1) * (δ ^ (α : ℝ))⁻¹ := by positivity
    linarith
  · -- the Hölder bound
    have hd0 : 0 ≤ |x - y| := abs_nonneg _
    have hda : 0 ≤ |x - y| ^ (α : ℝ) := Real.rpow_nonneg hd0 _
    have hCS : ∀ c : ℝ, c ≤ C → c * S * |x - y| ^ (α : ℝ) ≤ C * S * |x - y| ^ (α : ℝ) :=
      fun c hc ↦ mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc hS0) hda
    rcases lt_or_ge |x - y| δ with hxy | hxy
    · -- same component: mean value inequality
      obtain ⟨a, b, h, hxab⟩ := exists_isComponent' hO hR hδ hside (subset_closure hx)
      have hyab : y ∈ Icc a b := h.mem_Icc_of_lt hxab (subset_closure hy)
        (by rwa [abs_sub_comm])
      have hxI := h.mem_Ioo_of_mem hO hxab hx
      have hyI := h.mem_Ioo_of_mem hO hyab hy
      have hmv : ‖lineSol O k F g x - lineSol O k F g y‖ ≤ B * S * ‖x - y‖ :=
        (convex_Ioo a b).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun z hz ↦ (hder z (h.sub hz)).1.hasDerivWithinAt)
          (fun z hz ↦ (hbd z (subset_closure (h.sub hz))).2) hyI hxI
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmv
      have hxR := hR x (subset_closure hx)
      have hyR := hR y (subset_closure hy)
      have hdD : |x - y| ≤ Dm := by
        have := abs_sub (x) (y); have := abs_sub_le x 0 y
        simp only [sub_zero, zero_sub, abs_neg] at this
        linarith
      have hd1 := le_rpow_mul_rpow' hd0 hdD ha1
      have hF1 := hFH x hx y hy
      calc |(μ * lineSol O k F g x + F x) - (μ * lineSol O k F g y + F y)|
          ≤ μ * |lineSol O k F g x - lineSol O k F g y| + |F x - F y| := by
            have : (μ * lineSol O k F g x + F x) - (μ * lineSol O k F g y + F y) =
                μ * (lineSol O k F g x - lineSol O k F g y) + (F x - F y) := by ring
            rw [this]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_of_pos hμ]
        _ ≤ μ * (B * S * (Dm ^ (1 - (α : ℝ)) * |x - y| ^ (α : ℝ))) +
            Mf * |x - y| ^ (α : ℝ) := by
            gcongr
            exact hmv.trans (mul_le_mul_of_nonneg_left hd1 (by positivity))
        _ ≤ (μ * B * Dm ^ (1 - (α : ℝ)) + 1) * S * |x - y| ^ (α : ℝ) := by
            have : Mf * |x - y| ^ (α : ℝ) ≤ S * |x - y| ^ (α : ℝ) :=
              mul_le_mul_of_nonneg_right (by linarith) hda
            nlinarith
        _ ≤ C * S * |x - y| ^ (α : ℝ) := hCS _ (by
            have : 0 ≤ μ * B := by positivity
            have : 0 ≤ 2 * (μ * B + 1) * (δ ^ (α : ℝ))⁻¹ := by positivity
            linarith)
    · have h1 := one_le_inv_rpow_mul_rpow' hδ hxy ha0
      calc |(μ * lineSol O k F g x + F x) - (μ * lineSol O k F g y + F y)|
          ≤ (μ * B + 1) * S + (μ * B + 1) * S := (abs_sub _ _).trans (add_le_add (hG x hx)
            (hG y hy))
        _ = 2 * (μ * B + 1) * S * 1 := by ring
        _ ≤ 2 * (μ * B + 1) * S * ((δ ^ (α : ℝ))⁻¹ * |x - y| ^ (α : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 2 * (μ * B + 1) * (δ ^ (α : ℝ))⁻¹ * S * |x - y| ^ (α : ℝ) := by ring
        _ ≤ C * S * |x - y| ^ (α : ℝ) := hCS _ (by
            have : 0 ≤ μ * B * Dm ^ (1 - (α : ℝ)) := by positivity
            have : 0 ≤ μ * B := by positivity
            linarith)

end ReactionDiffusionLib.ObliqueProblem.BaseProblemOneDim
