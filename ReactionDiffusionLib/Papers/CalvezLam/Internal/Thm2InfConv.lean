/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Theorem 2: the spatial inf-convolution of a supersolution

Calvez–Lam (arXiv:1809.05317v1), Theorem 2 (uniqueness part, `u ≥ V` for supersolutions).
For a nonnegative function `u(t, x)`, locally Lipschitz on `[0, T) × ℝᵈ`, and `κ > 0`, the
spatial inf-convolution `w(t, x) = inf_z (u(t, z) + κ |x − z|²)` (`infConv`) is a semiconcave
regularisation of `u(t, ·)` from below. Here:

* `isLeast_infConv`: the infimum is attained, `0 ≤ w ≤ u` (`infConv_nonneg`, `infConv_le`);
* `continuous_infConv`: `w(t, ·)` is continuous;
* `infConv_le_infConv_add`: `w(s, y) ≤ w(t, y) + C (t − s)` for `s ≤ t` in a compact time
  interval and `y` bounded;
* `exists_sub_le_infConv_zero`: `w(0, ·) → g = u(0, ·)` from below, locally uniformly, as
  `κ → ∞`.
-/

public section

namespace CalvezLam.Internal

open Set Metric Filter Topology
open scoped NNReal RealInnerProductSpace

variable {d : ℕ}

/-- The space `ℝᵈ`, for the section variable `d`. -/
local macro "𝔼" : term => `(EuclideanSpace ℝ (Fin $(Lean.mkIdent `d)))

/-- Spatial inf-convolution `w(t, x) = inf_z (u(t, z) + κ ‖x − z‖²)`. -/
noncomputable def infConv (u : ℝ → 𝔼 → ℝ) (κ t : ℝ) (x : 𝔼) : ℝ :=
  sInf (Set.range fun z : 𝔼 ↦ u t z + κ * ‖x - z‖ ^ 2)

/-- The inf-convolution of a continuous nonnegative function is attained. -/
theorem isLeast_sInf_of_continuous {v : 𝔼 → ℝ} (hv : Continuous v) (hv0 : ∀ z, 0 ≤ v z)
    {κ : ℝ} (hκ : 0 < κ) (x : 𝔼) :
    IsLeast (range fun z ↦ v z + κ * ‖x - z‖ ^ 2)
      (sInf (range fun z ↦ v z + κ * ‖x - z‖ ^ 2)) := by
  set f : 𝔼 → ℝ := fun z ↦ v z + κ * ‖x - z‖ ^ 2 with hf
  have hfc : Continuous f := by fun_prop
  set r : ℝ := v x / κ + 1 with hr
  have hr1 : 1 ≤ r := by
    have : 0 ≤ v x / κ := div_nonneg (hv0 x) hκ.le
    linarith
  obtain ⟨z₀, -, hz₀⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x, mem_closedBall_self (by linarith)⟩ hfc.continuousOn
  have hmin : ∀ z, f z₀ ≤ f z := fun z ↦ by
    by_cases hz : z ∈ closedBall x r
    · exact hz₀ hz
    · have hxr : r < ‖x - z‖ := by
        rw [mem_closedBall, dist_comm, dist_eq_norm] at hz
        exact not_le.mp hz
      have h1 : f z₀ ≤ f x := hz₀ (mem_closedBall_self (by linarith))
      have h2 : f x = v x := by simp [hf]
      have h3 : κ * r = v x + κ := by
        rw [hr, mul_add, mul_div_cancel₀ _ hκ.ne', mul_one]
      have h4 : κ * r < κ * ‖x - z‖ ^ 2 := by
        have : r < ‖x - z‖ ^ 2 := by nlinarith
        exact mul_lt_mul_of_pos_left this hκ
      have h5 : f z = v z + κ * ‖x - z‖ ^ 2 := rfl
      linarith [hv0 z]
  have hl : IsLeast (range f) (f z₀) := ⟨mem_range_self z₀, by
    rintro _ ⟨z, rfl⟩
    exact hmin z⟩
  rw [hl.csInf_eq]
  exact hl

/-- A real number whose square is at most `A` is at most `1 + A`. -/
theorem le_one_add_of_sq_le {e A : ℝ} (he : 0 ≤ e) (h : e ^ 2 ≤ A) : e ≤ 1 + A := by
  nlinarith

section Slice

variable {u : ℝ → 𝔼 → ℝ} {T κ t : ℝ}

/-- A time slice of a function locally Lipschitz on `[0, T) × ℝᵈ` is continuous. -/
theorem continuous_slice
    (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))
    (ht : t ∈ Ico 0 T) : Continuous (u t) := by
  rw [← continuousOn_univ]
  exact hu.continuousOn.comp (Continuous.prodMk_right t).continuousOn
    fun z _ ↦ ⟨ht, mem_univ z⟩

variable (hu0 : ∀ t ∈ Ico 0 T, ∀ x, 0 ≤ u t x)
  (hu : LocallyLipschitzOn (Ico 0 T ×ˢ univ) (fun z : ℝ × 𝔼 ↦ u z.1 z.2))

include hu0 hu

/-- **(i)** The infimum defining `infConv` is attained. -/
theorem isLeast_infConv (hκ : 0 < κ) (ht : t ∈ Ico 0 T) (x : 𝔼) :
    IsLeast (range fun z ↦ u t z + κ * ‖x - z‖ ^ 2) (infConv u κ t x) :=
  isLeast_sInf_of_continuous (continuous_slice hu ht) (hu0 t ht) hκ x

/-- `infConv u κ t x ≤ u(t, z) + κ ‖x − z‖²` for every `z`. -/
theorem infConv_le_add (hκ : 0 < κ) (ht : t ∈ Ico 0 T) (x z : 𝔼) :
    infConv u κ t x ≤ u t z + κ * ‖x - z‖ ^ 2 :=
  (isLeast_infConv hu0 hu hκ ht x).2 (mem_range_self z)

/-- A minimiser `z` of `u(t, ·) + κ ‖x − ·‖²`. -/
theorem exists_eq_infConv (hκ : 0 < κ) (ht : t ∈ Ico 0 T) (x : 𝔼) :
    ∃ z, u t z + κ * ‖x - z‖ ^ 2 = infConv u κ t x :=
  (isLeast_infConv hu0 hu hκ ht x).1

/-- **(i)** `0 ≤ infConv u κ t x`. -/
theorem infConv_nonneg (hκ : 0 < κ) (ht : t ∈ Ico 0 T) (x : 𝔼) : 0 ≤ infConv u κ t x := by
  obtain ⟨z, hz⟩ := exists_eq_infConv hu0 hu hκ ht x
  rw [← hz]
  have := hu0 t ht z
  positivity

/-- **(i)** `infConv u κ t x ≤ u(t, x)`. -/
theorem infConv_le (hκ : 0 < κ) (ht : t ∈ Ico 0 T) (x : 𝔼) : infConv u κ t x ≤ u t x := by
  simpa using infConv_le_add hu0 hu hκ ht x x

/-- A minimiser `z` of `u(t, ·) + κ ‖x − ·‖²` satisfies `κ ‖x − z‖² ≤ u(t, x)`. -/
theorem mul_sq_le_of_eq_infConv (ht : t ∈ Ico 0 T) {x z : 𝔼}
    (hz : u t z + κ * ‖x - z‖ ^ 2 = infConv u κ t x) (hκ : 0 < κ) :
    κ * ‖x - z‖ ^ 2 ≤ u t x := by
  linarith [infConv_le hu0 hu hκ ht x, hu0 t ht z]

/-- **(ii)** `infConv u κ t ·` is continuous. -/
theorem continuous_infConv (hκ : 0 < κ) (ht : t ∈ Ico 0 T) : Continuous (infConv u κ t) := by
  have hc := continuous_slice hu ht
  refine continuous_iff_continuousAt.mpr fun x₀ ↦ ?_
  set K : ℝ := ‖x₀‖ + 1 with hK
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_closedBall_self (by positivity)))
  set ρ : ℝ := 1 + M / κ with hρ
  have hρ0 : 0 ≤ ρ := by positivity
  -- one-sided Lipschitz estimate on `closedBall 0 K`
  have key : ∀ x ∈ closedBall (0 : 𝔼) K, ∀ x' ∈ closedBall (0 : 𝔼) K,
      infConv u κ t x' ≤ infConv u κ t x + κ * (2 * K + 2 * ρ) * ‖x' - x‖ := by
    intro x hx x' hx'
    rw [mem_closedBall, dist_zero_right] at hx hx'
    obtain ⟨z, hz⟩ := exists_eq_infConv hu0 hu hκ ht x
    have h1 := mul_sq_le_of_eq_infConv hu0 hu ht hz hκ
    have h2 : u t x ≤ M := (le_abs_self _).trans (hM x (by simpa using hx))
    have h3 : ‖x - z‖ ^ 2 ≤ M / κ := by
      rw [le_div_iff₀ hκ]
      linarith
    have h4 : ‖x - z‖ ≤ ρ := le_one_add_of_sq_le (norm_nonneg _) h3
    have h5 := infConv_le_add hu0 hu hκ ht x' z
    have h6 : ‖x' - z‖ ≤ ‖x' - x‖ + ‖x - z‖ := norm_sub_le_norm_sub_add_norm_sub x' x z
    have h7 : ‖x' - x‖ ≤ 2 * K := (norm_sub_le x' x).trans (by linarith)
    have h8 : ‖x' - z‖ ^ 2 - ‖x - z‖ ^ 2 ≤ (2 * K + 2 * ρ) * ‖x' - x‖ := by
      have h9 : ‖x' - z‖ - ‖x - z‖ ≤ ‖x' - x‖ := by linarith
      have h10 : ‖x' - z‖ + ‖x - z‖ ≤ 2 * K + 2 * ρ := by linarith
      nlinarith [norm_nonneg (x' - z), norm_nonneg (x - z), norm_nonneg (x' - x)]
    have h11 : κ * (‖x' - z‖ ^ 2 - ‖x - z‖ ^ 2) ≤ κ * ((2 * K + 2 * ρ) * ‖x' - x‖) :=
      mul_le_mul_of_nonneg_left h8 hκ.le
    nlinarith
  set C : ℝ := κ * (2 * K + 2 * ρ) with hC
  have hL : LipschitzOnWith C.toNNReal (infConv u κ t) (closedBall (0 : 𝔼) K) :=
    LipschitzOnWith.of_dist_le_mul fun x hx x' hx' ↦ by
      have hC0 : 0 ≤ C := by positivity
      rw [Real.coe_toNNReal _ hC0, Real.dist_eq, dist_eq_norm, abs_le]
      have h1 := key x hx x' hx'
      have h2 := key x' hx' x hx
      rw [norm_sub_rev] at h1
      constructor <;> linarith
  exact (hL.continuousOn.continuousAt (closedBall_mem_nhds_of_mem
    (by rw [mem_ball, dist_zero_right, hK]; linarith)))

/-- **(iii)** Time regularity from one side:
`infConv u κ s y ≤ infConv u κ t y + C (t − s)` for `0 ≤ s ≤ t ≤ t₁ < T` and `‖y‖ ≤ K`. -/
theorem infConv_le_infConv_add (hκ : 0 < κ) {t₁ : ℝ} (ht₁ : t₁ < T) (K : ℝ) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 t₁, ∀ t ∈ Icc s t₁, ∀ y : 𝔼, ‖y‖ ≤ K →
      infConv u κ s y ≤ infConv u κ t y + C * (t - s) := by
  have hIco : Icc 0 t₁ ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht₁⟩
  have hsub : ∀ R : ℝ, Icc 0 t₁ ×ˢ closedBall (0 : 𝔼) R ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun R z hz ↦ ⟨hIco hz.1, mem_univ _⟩
  obtain ⟨U, hU⟩ := (isCompact_Icc.prod
    (isCompact_closedBall (0 : 𝔼) K)).exists_bound_of_continuousOn (hu.continuousOn.mono (hsub K))
  set K' : ℝ := K + (1 + U / κ) with hK'
  obtain ⟨Λ, hΛ⟩ := (hu.mono (hsub K')).exists_lipschitzOnWith_of_compact
    (isCompact_Icc.prod (isCompact_closedBall (0 : 𝔼) K'))
  refine ⟨Λ, fun s hs t ht y hy ↦ ?_⟩
  have ht' : t ∈ Icc 0 t₁ := ⟨hs.1.trans ht.1, ht.2⟩
  obtain ⟨z, hz⟩ := exists_eq_infConv hu0 hu hκ (hIco ht') y
  have h1 := mul_sq_le_of_eq_infConv hu0 hu (hIco ht') hz hκ
  have h2 : u t y ≤ U := (le_abs_self _).trans (hU (t, y) ⟨ht', by simpa using hy⟩)
  have h3 : ‖y - z‖ ^ 2 ≤ U / κ := by
    rw [le_div_iff₀ hκ]
    linarith
  have h4 : ‖y - z‖ ≤ 1 + U / κ := le_one_add_of_sq_le (norm_nonneg _) h3
  have hzK : ‖z‖ ≤ K' := by
    have := norm_le_norm_add_norm_sub' z y
    rw [norm_sub_rev] at this
    linarith
  have h5 := hΛ.dist_le_mul (s, z) ⟨hs, by simpa using hzK⟩ (t, z) ⟨ht', by simpa using hzK⟩
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
    abs_of_nonpos (by linarith [ht.1] : s - t ≤ 0)] at h5
  have h6 := infConv_le_add hu0 hu hκ (hIco hs) y z
  have h7 := le_abs_self (u s z - u t z)
  nlinarith

/-- **(iv)** At `t = 0`, `infConv u κ 0 → g = u(0, ·)` from below, locally uniformly, as
`κ → ∞`. -/
theorem exists_sub_le_infConv_zero (hT : 0 < T) {g : 𝔼 → ℝ} (hug : ∀ x, u 0 x = g x) (K ε : ℝ)
    (hε : 0 < ε) : ∃ κ₀ > 0, ∀ κ ≥ κ₀, ∀ y : 𝔼, ‖y‖ ≤ K → g y - ε ≤ infConv u κ 0 y := by
  have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hT⟩
  have hsub : ∀ R : ℝ, {(0 : ℝ)} ×ˢ closedBall (0 : 𝔼) R ⊆ Ico 0 T ×ˢ (univ : Set 𝔼) :=
    fun R z hz ↦ ⟨by rw [hz.1]; exact h0, mem_univ _⟩
  obtain ⟨G, hG⟩ := (isCompact_closedBall (0 : 𝔼) K).exists_bound_of_continuousOn
    (continuous_slice hu h0).continuousOn
  obtain ⟨Λ, hΛ⟩ := (hu.mono (hsub (K + 1))).exists_lipschitzOnWith_of_compact
    (isCompact_singleton.prod (isCompact_closedBall (0 : 𝔼) (K + 1)))
  set δ : ℝ := min 1 (ε / (Λ + 1)) with hδ
  have hδ0 : 0 < δ := lt_min one_pos (by positivity)
  have hG0 : 0 ≤ |G| := abs_nonneg G
  refine ⟨|G| / δ ^ 2 + 1, by positivity, fun κ hκ y hy ↦ ?_⟩
  have hκ0 : 0 < κ := lt_of_lt_of_le (by positivity) hκ
  obtain ⟨z, hz⟩ := exists_eq_infConv hu0 hu hκ0 h0 y
  have h1 := mul_sq_le_of_eq_infConv hu0 hu h0 hz hκ0
  have h2 : u 0 y ≤ |G| := (le_abs_self _).trans ((hG y (by simpa using hy)).trans (le_abs_self _))
  have h3 : ‖y - z‖ ^ 2 < δ ^ 2 := by
    have h4 : |G| < κ * δ ^ 2 := by
      have h5 : |G| / δ ^ 2 < κ := by linarith
      rwa [div_lt_iff₀ (by positivity)] at h5
    by_contra hcon
    have h6 : κ * δ ^ 2 ≤ κ * ‖y - z‖ ^ 2 := mul_le_mul_of_nonneg_left (not_lt.mp hcon) hκ0.le
    linarith
  have h7 : ‖y - z‖ < δ := by
    by_contra hcon
    have : δ ^ 2 ≤ ‖y - z‖ ^ 2 := pow_le_pow_left₀ hδ0.le (not_lt.mp hcon) 2
    linarith
  have h8 : ‖y - z‖ < 1 := h7.trans_le (min_le_left _ _)
  have hzK : ‖z‖ ≤ K + 1 := by
    have := norm_le_norm_add_norm_sub' z y
    rw [norm_sub_rev] at this
    linarith
  have h9 := hΛ.dist_le_mul ((0 : ℝ), y) ⟨rfl, by simp; linarith⟩ (0, z)
    ⟨rfl, by simpa using hzK⟩
  rw [Real.dist_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h9
  have h10 : (Λ : ℝ) * ‖y - z‖ ≤ ε := by
    have h11 : (Λ : ℝ) * ‖y - z‖ ≤ Λ * (ε / (Λ + 1)) :=
      mul_le_mul_of_nonneg_left (h7.le.trans (min_le_right _ _)) Λ.coe_nonneg
    have h12 : (Λ : ℝ) * (ε / (Λ + 1)) ≤ ε := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith [Λ.coe_nonneg]
    linarith
  rw [← hz, ← hug y]
  have := le_abs_self (u 0 y - u 0 z)
  nlinarith [sq_nonneg ‖y - z‖]

end Slice

end CalvezLam.Internal
