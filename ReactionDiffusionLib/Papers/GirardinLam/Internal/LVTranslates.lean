/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Papers.GirardinLam.Internal.LVUniformBounds
public import ReactionDiffusionLib.LiouvilleKPPAndLV.LVEntirePositiveInfConstant
import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.BoxLimitClassicalC12
import ReactionDiffusionLib.Foundations.HeatKernelDuhamel.DiagonalArzelaAscoli
import ReactionDiffusionLib.Foundations.StrongMaxPrinCoopSys.ClassicalTranslateDiffHasC21

/-!
# Limits of translates of a classical solution

For a classical solution with data in `[0, 1]` and points `sₙ = (tₙ, xₙ)` with `tₙ → ∞`, a
subsequence of the translates `(u, v)(· + sₙ)` converges (locally uniformly, with the
derivatives) to an entire classical solution (`exists_entire_limit`). Compactness: diagonal
Arzelà–Ascoli (`Heat.translates_converge`) for the uniformly continuous cut-offs of
`LVUniformBounds`; the limit is classical by `Heat.isClassicalC12_of_box_limit`; the time
derivative converges because it equals `u_xx + u(1 − u − av)` for large times.

## Main statements

* `exists_entire_limit`
-/

public section

namespace GirardinLam.Internal

open Set Filter Topology Real Function ReactionDiffusionLib ReactionDiffusionLib.Competition

variable {d r a b : ℝ} {u₀ v₀ : ℝ → ℝ} {u v : ℝ → ℝ → ℝ}

/-- Composition of a uniformly convergent bounded sequence with a continuous function. -/
theorem tendstoUniformlyOn_comp_of_bdd {F : ℕ → ℝ × ℝ → Fin 6 → ℝ} {f : ℝ × ℝ → Fin 6 → ℝ}
    {K : Set (ℝ × ℝ)} {B : ℝ} (hF : ∀ n p k, |F n p k| ≤ B) (hf : ∀ p k, |f p k| ≤ B)
    (h : TendstoUniformlyOn F f atTop K) {G : (Fin 6 → ℝ) → ℝ} (hG : Continuous G) :
    TendstoUniformlyOn (fun n p => G (F n p)) (fun p => G (f p)) atTop K := by
  set S : Set (Fin 6 → ℝ) := univ.pi fun _ => Icc (-B) B
  have hS : IsCompact S := isCompact_univ_pi fun _ => isCompact_Icc
  exact UniformContinuousOn.comp_tendstoUniformlyOn_eventually
    (Eventually.of_forall fun n p _ k _ => abs_le.1 (hF n p k))
    (fun p _ k _ => abs_le.1 (hf p k)) (hS.uniformContinuousOn_of_continuous hG.continuousOn) h

/-- **Entire limits of translates.** -/
theorem exists_entire_limit (hd : 0 < d) (hr : 0 < r) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu₀I : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) (hv₀I : ∀ x, v₀ x ∈ Icc (0 : ℝ) 1)
    (hsol : IsLVClassicalSolution d r a b u₀ v₀ u v) {s : ℕ → ℝ × ℝ}
    (hs : Tendsto (fun n => (s n).1) atTop atTop) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U V : ℝ × ℝ → ℝ, Liouville.IsLVC21 d r a b 0 U V ∧
      (∀ p, Tendsto (fun n => u (p.1 + (s (φ n)).1) (p.2 + (s (φ n)).2)) atTop (𝓝 (U p))) ∧
      ∀ p, Tendsto (fun n => v (p.1 + (s (φ n)).1) (p.2 + (s (φ n)).2)) atTop (𝓝 (V p)) := by
  have hmem := lvClassical_mem_Icc hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨uc1, uc2, uc3, vc1, vc2, vc3, B, hB⟩ := lvClassical_uniform hd hr ha hb hu₀I hv₀I hsol
  obtain ⟨-, -, hu, hv, -, -, heq⟩ := hsol
  obtain ⟨hdu, cu, cuT, cuX, cuXX⟩ := hu
  obtain ⟨hdv, cv, cvT, cvX, cvXX⟩ := hv
  set ψ := cutψ (5 / 2)
  set ψ' := cutψ' (5 / 2)
  have hs52 : (0 : ℝ) < 5 / 2 := by norm_num
  set Q := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  have hQ : ∀ τ, 0 < τ → ∀ x, (τ, x) ∈ Q := fun τ hτ x => ⟨hτ, trivial⟩
  -- the six functions
  set f : ℝ × ℝ → Fin 6 → ℝ := fun p => ![ψ p.1 * u p.1 p.2, ψ p.1 * deriv (u p.1) p.2,
    ψ p.1 * deriv (deriv (u p.1)) p.2, ψ p.1 * v p.1 p.2, ψ p.1 * deriv (v p.1) p.2,
    ψ p.1 * deriv (deriv (v p.1)) p.2] with hf
  have hfb : ∀ p k, |f p k| ≤ B := by
    intro p k
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := hB p.1 p.2
    fin_cases k
    · exact b1
    · exact b2
    · exact b3
    · exact b4
    · exact b5
    · exact b6
  have hfu : UniformContinuous f := by
    refine uniformContinuous_pi.2 fun k => ?_
    fin_cases k
    · exact uc1
    · exact uc2
    · exact uc3
    · exact vc1
    · exact vc2
    · exact vc3
  obtain ⟨φ, hφ, F, hconv⟩ := Heat.translates_converge hfb hfu s
  have hcomp : ∀ k j, TendstoUniformlyOn (fun n p => f (p + s (φ n)) k) (fun p => F p k) atTop
      (Heat.box j) := fun k j =>
    (uniformContinuous_pi.1 uniformContinuous_id k).comp_tendstoUniformlyOn (hconv j)
  have hFb : ∀ p k, |F p k| ≤ B := by
    intro p k
    obtain ⟨j, hj⟩ := Heat.box_mem_nhds p
    have := ((hcomp k j).tendsto_at (mem_of_mem_nhds hj))
    exact le_of_tendsto' ((continuous_abs.tendsto _).comp this) fun n => hfb _ k
  -- large times on each box
  have hlarge : ∀ j : ℕ, ∀ᶠ n in atTop, ∀ p ∈ Heat.box j, 7 / 2 < (p + s (φ n)).1 := by
    intro j
    have := (hs.comp hφ.tendsto_atTop).eventually_gt_atTop ((j : ℝ) + 1 + 7 / 2)
    filter_upwards [this] with n hn p hp
    have h1 := hp.1.1
    simp only [Function.comp_apply] at hn
    simp only [Prod.fst_add]
    linarith
  have hψ1 : ∀ τ, 7 / 2 < τ → ψ τ = 1 := fun τ hτ => cutψ_eq_one (by linarith)
  have hψ'0 : ∀ τ, 7 / 2 < τ → ψ' τ = 0 := fun τ hτ => cutψ'_eq_zero_of_gt (by linarith)
  -- derivatives of the cut functions, for all times
  have huT : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => u τ x) (deriv (fun s => u s x) τ) τ :=
    fun τ hτ x => (hdu (τ, x) (hQ τ hτ x)).1.hasDerivAt
  have huX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (u τ) (deriv (u τ) x) x :=
    fun τ hτ x => (hdu (τ, x) (hQ τ hτ x)).2.1.hasDerivAt
  have huXX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (deriv (u τ)) (deriv (deriv (u τ)) x) x :=
    fun τ hτ x => (hdu (τ, x) (hQ τ hτ x)).2.2.hasDerivAt
  have hvT : ∀ τ, 0 < τ → ∀ x, HasDerivAt (fun τ => v τ x) (deriv (fun s => v s x) τ) τ :=
    fun τ hτ x => (hdv (τ, x) (hQ τ hτ x)).1.hasDerivAt
  have hvX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (v τ) (deriv (v τ) x) x :=
    fun τ hτ x => (hdv (τ, x) (hQ τ hτ x)).2.1.hasDerivAt
  have hvXX : ∀ τ, 0 < τ → ∀ x, HasDerivAt (deriv (v τ)) (deriv (deriv (v τ)) x) x :=
    fun τ hτ x => (hdv (τ, x) (hQ τ hτ x)).2.2.hasDerivAt
  -- continuity of the cut functions
  have ccu := cutoff_continuous1 (F := u) hs52 cu
  have ccuX := cutoff_continuous1 (F := fun τ x => deriv (u τ) x) hs52 cuX
  have ccuXX := cutoff_continuous1 (F := fun τ x => deriv (deriv (u τ)) x) hs52 cuXX
  have ccuT := cutoff_continuous (F := fun τ x => deriv (fun s => u s x) τ) (G := u) hs52 cuT cu
  have ccv := cutoff_continuous1 (F := v) hs52 cv
  have ccvX := cutoff_continuous1 (F := fun τ x => deriv (v τ) x) hs52 cvX
  have ccvXX := cutoff_continuous1 (F := fun τ x => deriv (deriv (v τ)) x) hs52 cvXX
  have ccvT := cutoff_continuous (F := fun τ x => deriv (fun s => v s x) τ) (G := v) hs52 cvT cv
  have htr : ∀ n, Continuous fun p : ℝ × ℝ => (p + s (φ n)) := fun n => by fun_prop
  -- `U`
  set G₁ : (Fin 6 → ℝ) → ℝ := fun y => y 2 + y 0 * (1 - y 0 - a * y 3) with hG₁def
  set G₂ : (Fin 6 → ℝ) → ℝ := fun y => d * y 5 + r * y 3 * (1 - y 3 - b * y 0) with hG₂def
  have hG₁ : Continuous G₁ := by fun_prop
  have hG₂ : Continuous G₂ := by fun_prop
  obtain ⟨hUcl, hUt, hUx, hUxx⟩ := Heat.isClassicalC12_of_box_limit
    (u := fun n p => f (p + s (φ n)) 0)
    (ut := fun n p => ψ (p + s (φ n)).1 * deriv (fun σ => u σ (p + s (φ n)).2) (p + s (φ n)).1 +
      ψ' (p + s (φ n)).1 * u (p + s (φ n)).1 (p + s (φ n)).2)
    (ux := fun n p => f (p + s (φ n)) 1) (uxx := fun n p => f (p + s (φ n)) 2)
    (Ut := fun p => G₁ (F p)) (Ux := fun p => F p 1) (Uxx := fun p => F p 2)
    (fun n => ccu.comp (htr n)) (fun n => ccuT.comp (htr n)) (fun n => ccuX.comp (htr n))
    (fun n => ccuXX.comp (htr n))
    (fun n t y => by
      have := (cutoff_hasDerivAt_t hs52 huT (t + (s (φ n)).1) (y + (s (φ n)).2)).comp_add_const
        t (s (φ n)).1
      simpa [hf] using this)
    (fun n t y => by
      have := (cutoff_hasDerivAt_x hs52 huX (t + (s (φ n)).1) (y + (s (φ n)).2)).comp_add_const
        y (s (φ n)).2
      simpa [hf] using this)
    (fun n t y => by
      have := (cutoff_hasDerivAt_x hs52 huXX (t + (s (φ n)).1) (y + (s (φ n)).2)).comp_add_const
        y (s (φ n)).2
      simpa [hf] using this)
    (hcomp 0) (fun j => by
      refine (tendstoUniformlyOn_comp_of_bdd (fun n p k => hfb _ k) hFb (hconv j) hG₁ |>
        fun h => h.congr ?_)
      filter_upwards [hlarge j] with n hn p hp
      have ht := hn p hp
      have h0 : 0 < (p + s (φ n)).1 := by linarith
      have e := (heq _ h0 (p + s (φ n)).2).1
      have ht' : 7 / 2 < p.1 + (s (φ n)).1 := by simpa using ht
      simp only [Prod.fst_add, Prod.snd_add] at e
      simp [hG₁def, hf, hψ1 _ ht', hψ'0 _ ht']
      linarith)
    (hcomp 1) (hcomp 2)
  -- `V`
  obtain ⟨hVcl, hVt, hVx, hVxx⟩ := Heat.isClassicalC12_of_box_limit
    (u := fun n p => f (p + s (φ n)) 3)
    (ut := fun n p => ψ (p + s (φ n)).1 * deriv (fun σ => v σ (p + s (φ n)).2) (p + s (φ n)).1 +
      ψ' (p + s (φ n)).1 * v (p + s (φ n)).1 (p + s (φ n)).2)
    (ux := fun n p => f (p + s (φ n)) 4) (uxx := fun n p => f (p + s (φ n)) 5)
    (Ut := fun p => G₂ (F p)) (Ux := fun p => F p 4) (Uxx := fun p => F p 5)
    (fun n => ccv.comp (htr n)) (fun n => ccvT.comp (htr n)) (fun n => ccvX.comp (htr n))
    (fun n => ccvXX.comp (htr n))
    (fun n t y => by
      have := (cutoff_hasDerivAt_t hs52 hvT (t + (s (φ n)).1) (y + (s (φ n)).2)).comp_add_const
        t (s (φ n)).1
      simpa [hf] using this)
    (fun n t y => by
      have := (cutoff_hasDerivAt_x hs52 hvX (t + (s (φ n)).1) (y + (s (φ n)).2)).comp_add_const
        y (s (φ n)).2
      simpa [hf] using this)
    (fun n t y => by
      have := (cutoff_hasDerivAt_x hs52 hvXX (t + (s (φ n)).1) (y + (s (φ n)).2)).comp_add_const
        y (s (φ n)).2
      simpa [hf] using this)
    (hcomp 3) (fun j => by
      refine (tendstoUniformlyOn_comp_of_bdd (fun n p k => hfb _ k) hFb (hconv j) hG₂ |>
        fun h => h.congr ?_)
      filter_upwards [hlarge j] with n hn p hp
      have ht := hn p hp
      have h0 : 0 < (p + s (φ n)).1 := by linarith
      have e := (heq _ h0 (p + s (φ n)).2).2
      have ht' : 7 / 2 < p.1 + (s (φ n)).1 := by simpa using ht
      simp only [Prod.fst_add, Prod.snd_add] at e
      simp [hG₂def, hf, hψ1 _ ht', hψ'0 _ ht']
      linarith)
    (hcomp 4) (hcomp 5)
  refine ⟨φ, hφ, fun p => F p 0, fun p => F p 3, ?_, fun p => ?_, fun p => ?_⟩
  · refine ⟨_, _, _, _, _, _, MaxPrin.hasC21_of_classical hUcl, MaxPrin.hasC21_of_classical hVcl,
      fun p => ?_, fun p => ?_⟩
    · simp only
      rw [hUt p.1 p.2, hUxx p.1 p.2]
      simp only [G₁, zero_mul, sub_zero]
      ring
    · simp only
      rw [hVt p.1 p.2, hVxx p.1 p.2]
      simp only [G₂, zero_mul, sub_zero]
      ring
  · obtain ⟨j, hj⟩ := Heat.box_mem_nhds p
    refine ((hcomp 0 j).tendsto_at (mem_of_mem_nhds hj)).congr' ?_
    filter_upwards [hlarge j] with n hn
    have ht : 7 / 2 < p.1 + (s (φ n)).1 := by simpa using hn p (mem_of_mem_nhds hj)
    simp only [hf, Matrix.cons_val_zero, Prod.fst_add, Prod.snd_add, hψ1 _ ht, one_mul]
  · obtain ⟨j, hj⟩ := Heat.box_mem_nhds p
    refine ((hcomp 3 j).tendsto_at (mem_of_mem_nhds hj)).congr' ?_
    filter_upwards [hlarge j] with n hn
    have ht : 7 / 2 < p.1 + (s (φ n)).1 := by simpa using hn p (mem_of_mem_nhds hj)
    simp only [hf, Matrix.cons_val, Prod.fst_add, Prod.snd_add, hψ1 _ ht, one_mul]

end GirardinLam.Internal

end
