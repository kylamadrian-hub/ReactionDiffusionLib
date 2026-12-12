/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.BoxLimitClassicalC12

/-!
# Compactness of translates

`system_compactness`: let `w` be a bounded classical solution of
`w_t = d_i w_yy + c w_y + H(w)_i` in classical form (`IsClassicalC12` components, equation
written with `deriv`), with `H ∈ C²`. For any shifts `s n ∈ ℝ²`, a subsequence of the
translates `w(· + s n)` converges uniformly on every box `[−(j+1), j+1]²`, together with
`∂_y w`, `∂_y² w`, `∂_t w`. The limit `W` is again a bounded classical solution of the same
system.

`system_uniformContinuous` supplies the uniform continuity and bounds of `w`, `∂_y w`, `∂_y² w`,
`∂_t w`.
-/

public section

namespace ReactionDiffusionLib.Heat

open Set MeasureTheory Real Filter Topology Function

/-- **Uniform continuity and bounds** of `w_i`, `∂_y w_i`, `∂_y² w_i`, `∂_t w_i`. -/
theorem system_uniformContinuous {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : ContDiff ℝ 2 H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) :
    ∃ B : ℝ, ∀ i,
      UniformContinuous (fun p => w p i) ∧
      UniformContinuous (fun p : ℝ × ℝ => deriv (fun z => w (p.1, z) i) p.2) ∧
      UniformContinuous (fun p : ℝ × ℝ => deriv (deriv fun z => w (p.1, z) i) p.2) ∧
      UniformContinuous (fun p : ℝ × ℝ => deriv (fun τ => w (τ, p.2) i) p.1) ∧
      ∀ p : ℝ × ℝ, |w p i| ≤ B ∧ |deriv (fun z => w (p.1, z) i) p.2| ≤ B ∧
        |deriv (deriv fun z => w (p.1, z) i) p.2| ≤ B ∧ |deriv (fun τ => w (τ, p.2) i) p.1| ≤ B
    := by
  obtain ⟨M, F, Lg, Lgx, hM0, hF0, hall⟩ := system_bounds_lipschitz hd hH hcl heq hbdd
  have hH1 : ContDiff ℝ 1 H := hH.of_le (by norm_num)
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_box hH1 M
  have hwc : Continuous w := continuous_pi fun i => (hcl i).1
  -- scalar facts for each component
  have huc : ∀ i, UniformContinuous (uncurry fun τ x => w (τ, x) i) ∧
      UniformContinuous (uncurry fun τ x => deriv (fun z => w (τ, z) i) x) ∧
      UniformContinuous (uncurry fun τ x => deriv (deriv fun z => w (τ, z) i) x) ∧
      (∀ τ x, |deriv (fun z => w (τ, z) i) x| ≤ (M + 2 * F) / √(π * d i)) ∧
      (∀ τ x, |deriv (deriv fun z => w (τ, z) i) x| ≤
        ((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i)) := by
    intro i
    obtain ⟨c0, ct, cx, cxx, ht, hx, hxx⟩ := IsClassicalC12.continuous_curried (hcl i)
    obtain ⟨hM, hF, hgl, hgxl⟩ := hall i
    have cg : Continuous (uncurry fun τ x => H (w (τ, x)) i) :=
      (continuous_apply i).comp (hH.continuous.comp hwc)
    exact classical_uniformContinuous (hd i) c0 ct cx cxx cg ht hx hxx (fun τ x => hM _)
        (fun τ x => hF _)
      (fun τ x => heq τ x i) hgl
      (gx := fun τ x => (fderiv ℝ H (w (τ, x)) (fun j => deriv (fun z => w (τ, z) j) x)) i)
      (fun τ x => hasDerivAt_reaction_comp hH hcl τ x i) hgxl
  -- `H ∘ w` is uniformly continuous
  have hwv : UniformContinuous w := uniformContinuous_pi.2 fun i => (huc i).1
  have hnorm : ∀ p, ‖w p‖ ≤ M := fun p => by
    rw [pi_norm_le_iff_of_nonneg hM0]; intro j; rw [Real.norm_eq_abs]; exact (hall j).1 p
  have hHw : ∀ i, UniformContinuous fun p => H (w p) i := by
    intro i
    rw [Metric.uniformContinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hδw⟩ := Metric.uniformContinuous_iff.1 hwv (ε / (K + 1)) (by positivity)
    refine ⟨δ, hδ, fun {p q} hpq => ?_⟩
    have h1 := hδw hpq
    rw [dist_eq_norm] at h1
    rw [Real.dist_eq]
    have h2 : |H (w p) i - H (w q) i| ≤ ‖H (w p) - H (w q)‖ := by
      have := norm_le_pi_norm (H (w p) - H (w q)) i
      rwa [Pi.sub_apply, Real.norm_eq_abs] at this
    calc _ ≤ _ := h2
      _ ≤ K * ‖w p - w q‖ := hK _ _ (hnorm p) (hnorm q)
      _ ≤ K * (ε / (K + 1)) := mul_le_mul_of_nonneg_left h1.le hK0
      _ < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  -- the common bound
  set b : ι → ℝ := fun i => M + (M + 2 * F) / √(π * d i) +
    ((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i) +
    (d i * (((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i)) +
      |c| * ((M + 2 * F) / √(π * d i)) + F)
  set B := ∑ i, b i
  have hLg0 : 0 ≤ Lg := by
    have := (abs_nonneg _).trans ((hall (Classical.arbitrary ι)).2.2.1 0 1 0)
    norm_num at this; exact this
  have hbi : ∀ i, b i ≤ B := fun i =>
    Finset.single_le_sum (f := b) (fun i _ => by have := hd i; positivity) (Finset.mem_univ i)
  refine ⟨B, fun i => ⟨(huc i).1, (huc i).2.1, (huc i).2.2.1, ?_, fun p => ?_⟩⟩
  · have e : (fun p : ℝ × ℝ => deriv (fun τ => w (τ, p.2) i) p.1) = fun p =>
        d i * deriv (deriv fun z => w (p.1, z) i) p.2 + c * deriv (fun z => w (p.1, z) i) p.2 +
          H (w p) i := by
      funext p; exact heq p.1 p.2 i
    rw [e]
    have u1 : UniformContinuous fun p : ℝ × ℝ =>
        d i * deriv (deriv fun z => w (p.1, z) i) p.2 := (huc i).2.2.1.const_smul (d i)
    have u2 : UniformContinuous fun p : ℝ × ℝ => c * deriv (fun z => w (p.1, z) i) p.2 :=
      (huc i).2.1.const_smul c
    exact (u1.add u2).add (hHw i)
  · have hb0 := (hall i).1 p
    have hb1 := (huc i).2.2.2.1 p.1 p.2
    have hb2 := (huc i).2.2.2.2 p.1 p.2
    have hb3 : |deriv (fun τ => w (τ, p.2) i) p.1| ≤
        d i * (((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i)) +
          |c| * ((M + 2 * F) / √(π * d i)) + F := by
      rw [heq p.1 p.2 i]
      have h1 := abs_add_three (d i * deriv (deriv fun z => w (p.1, z) i) p.2)
        (c * deriv (fun z => w (p.1, z) i) p.2) (H (w (p.1, p.2)) i)
      rw [abs_mul, abs_mul, abs_of_pos (hd i)] at h1
      have := (hall i).2.1 (p.1, p.2)
      have := mul_le_mul_of_nonneg_left hb2 (hd i).le
      have := mul_le_mul_of_nonneg_left hb1 (abs_nonneg c)
      linarith
    have hpos : ∀ x : ℝ, 0 ≤ x → x ≤ b i → x ≤ B := fun x _ hx => hx.trans (hbi i)
    have h0 : 0 ≤ (M + 2 * F) / √(π * d i) := by have := hd i; positivity
    have h1 : 0 ≤ ((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i) := by
      have := hd i; positivity
    have h3 : 0 ≤ d i * (((M + 2 * F) / √(π * d i) + 2 * Lg) / √(π * d i)) +
        |c| * ((M + 2 * F) / √(π * d i)) + F := by have := hd i; positivity
    refine ⟨(hb0.trans ?_).trans (hbi i), (hb1.trans ?_).trans (hbi i),
      (hb2.trans ?_).trans (hbi i), (hb3.trans ?_).trans (hbi i)⟩ <;>
      simp only [b] <;> linarith

/-- Selector for the four bundled functions. -/
private def pick4 (a b c d : ℝ) : ℕ → ℝ
  | 0 => a
  | 1 => b
  | 2 => c
  | _ => d

/-- **Compactness of translates** of bounded classical solutions of systems. -/
theorem system_compactness {ι : Type*} [Fintype ι] [Nonempty ι] {c : ℝ} {d : ι → ℝ}
    {H : (ι → ℝ) → (ι → ℝ)} {w : ℝ × ℝ → ι → ℝ} (hd : ∀ i, 0 < d i) (hH : ContDiff ℝ 2 H)
    (hcl : ∀ i, IsClassicalC12 (fun p => w p i))
    (heq : ∀ t y i, deriv (fun s => w (s, y) i) t =
      d i * deriv (deriv (fun z => w (t, z) i)) y + c * deriv (fun z => w (t, z) i) y +
        H (w (t, y)) i)
    (hbdd : ∃ M : ℝ, ∀ p i, |w p i| ≤ M) (s : ℕ → ℝ × ℝ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ W : ℝ × ℝ → ι → ℝ,
      (∀ i, IsClassicalC12 (fun p => W p i)) ∧
      (∀ t y i, deriv (fun s => W (s, y) i) t =
        d i * deriv (deriv (fun z => W (t, z) i)) y + c * deriv (fun z => W (t, z) i) y +
          H (W (t, y)) i) ∧
      (∃ M : ℝ, ∀ p i, |W p i| ≤ M) ∧
      ∀ i j,
        TendstoUniformlyOn (fun n p => w (p + s (φ n)) i) (fun p => W p i) atTop (box j) ∧
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) =>
            deriv (fun z => w ((p + s (φ n)).1, z) i) (p + s (φ n)).2)
          (fun p => deriv (fun z => W (p.1, z) i) p.2) atTop (box j) ∧
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) =>
            deriv (deriv fun z => w ((p + s (φ n)).1, z) i) (p + s (φ n)).2)
          (fun p => deriv (deriv fun z => W (p.1, z) i) p.2) atTop (box j) ∧
        TendstoUniformlyOn (fun n (p : ℝ × ℝ) =>
            deriv (fun τ => w (τ, (p + s (φ n)).2) i) (p + s (φ n)).1)
          (fun p => deriv (fun τ => W (τ, p.2) i) p.1) atTop (box j) := by
  obtain ⟨B, hB⟩ := system_uniformContinuous hd hH hcl heq hbdd
  set f : ℝ × ℝ → ι × Fin 4 → ℝ := fun p k => pick4 (w p k.1)
    (deriv (fun z => w (p.1, z) k.1) p.2) (deriv (deriv fun z => w (p.1, z) k.1) p.2)
    (deriv (fun τ => w (τ, p.2) k.1) p.1) k.2.val
  have hfu : UniformContinuous f := by
    refine uniformContinuous_pi.2 fun k => ?_
    obtain ⟨i, m, hm⟩ := k
    obtain ⟨h0, h1, h2, h3, -⟩ := hB i
    interval_cases m
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  have hfb : ∀ p k, |f p k| ≤ B := by
    intro p k
    obtain ⟨i, m, hm⟩ := k
    obtain ⟨b0, b1, b2, b3⟩ := (hB i).2.2.2.2 p
    interval_cases m
    · exact b0
    · exact b1
    · exact b2
    · exact b3
  obtain ⟨φ, hφ, F, hF⟩ := translates_converge hfb hfu s
  have hc : ∀ k j, TendstoUniformlyOn (fun n p => f (p + s (φ n)) k) (fun p => F p k) atTop
      (box j) := fun k j =>
    (uniformContinuous_pi.1 uniformContinuous_id k).comp_tendstoUniformlyOn (hF j)
  have hfc : ∀ k n, Continuous fun p => f (p + s (φ n)) k := fun k n =>
    ((uniformContinuous_pi.1 hfu k).continuous).comp (continuous_id.add continuous_const)
  -- the limit of each component is classical
  have hlim : ∀ i, IsClassicalC12 (fun p => F p (i, 0)) ∧
      (∀ t y, deriv (fun r => F (r, y) (i, 0)) t = F (t, y) (i, 3)) ∧
      (∀ t y, deriv (fun z => F (t, z) (i, 0)) y = F (t, y) (i, 1)) ∧
      (∀ t y, deriv (deriv fun z => F (t, z) (i, 0)) y = F (t, y) (i, 2)) := by
    intro i
    refine isClassicalC12_of_box_limit (u := fun n p => f (p + s (φ n)) (i, 0))
      (ut := fun n p => f (p + s (φ n)) (i, 3)) (ux := fun n p => f (p + s (φ n)) (i, 1))
      (uxx := fun n p => f (p + s (φ n)) (i, 2)) (hfc _) (hfc _) (hfc _) (hfc _)
      (fun n t y => ?_) (fun n t y => ?_) (fun n t y => ?_) (hc _) (hc _) (hc _) (hc _)
    · exact ((hcl i).2.1 (t + (s (φ n)).1) (y + (s (φ n)).2)).hasDerivAt.comp_add_const t _
    · exact ((hcl i).2.2.1 (t + (s (φ n)).1) (y + (s (φ n)).2)).hasDerivAt.comp_add_const y _
    · exact ((hcl i).2.2.2.1 (t + (s (φ n)).1) (y + (s (φ n)).2)).hasDerivAt.comp_add_const y _
  set W : ℝ × ℝ → ι → ℝ := fun p i => F p (i, 0)
  refine ⟨φ, hφ, W, fun i => (hlim i).1, fun t y i => ?_, ⟨B, fun p i => ?_⟩,
    fun i j => ⟨hc (i, 0) j, ?_, ?_, ?_⟩⟩
  · -- the equation passes to the limit
    rw [(hlim i).2.1, (hlim i).2.2.1, (hlim i).2.2.2]
    set q : ℕ → ℝ × ℝ := fun n => (t, y) + s (φ n)
    have hw : Tendsto (fun n => w (q n)) atTop (𝓝 (W (t, y))) :=
      tendsto_pi_nhds.2 fun i' => tendsto_of_box_limit (hc (i', 0)) (t, y)
    have hH' : Tendsto (fun n => H (w (q n)) i) atTop (𝓝 (H (W (t, y)) i)) :=
      ((continuous_apply i).tendsto _).comp ((hH.continuous.tendsto _).comp hw)
    have hR := (((tendsto_of_box_limit (hc (i, 2)) (t, y)).const_mul (d i)).add
      ((tendsto_of_box_limit (hc (i, 1)) (t, y)).const_mul c)).add hH'
    have hL := tendsto_of_box_limit (hc (i, 3)) (t, y)
    refine tendsto_nhds_unique hL (hR.congr fun n => ?_)
    exact (heq (q n).1 (q n).2 i).symm
  · exact le_of_tendsto' (tendsto_of_box_limit (hc (i, 0)) p).abs fun n => hfb _ _
  · have e : (fun p : ℝ × ℝ => deriv (fun z => W (p.1, z) i) p.2) = fun p => F p (i, 1) :=
      funext fun p => (hlim i).2.2.1 p.1 p.2
    rw [e]; exact hc (i, 1) j
  · have e : (fun p : ℝ × ℝ => deriv (deriv fun z => W (p.1, z) i) p.2) =
        fun p => F p (i, 2) := funext fun p => (hlim i).2.2.2 p.1 p.2
    rw [e]; exact hc (i, 2) j
  · have e : (fun p : ℝ × ℝ => deriv (fun τ => W (τ, p.2) i) p.1) = fun p => F p (i, 3) :=
      funext fun p => (hlim i).2.1 p.1 p.2
    rw [e]; exact hc (i, 3) j

end ReactionDiffusionLib.Heat
