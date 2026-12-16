/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch02.Cutoff
public import Mathlib.Analysis.Calculus.DerivativeTest
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Krylov, Lemma 2.1.7 (p. 50): the maximum principle

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
Chapter 2, §1, p. 50:

"**7. Lemma.** Let `u` be a bounded from above function on `ℝ^{d+1}` having continuous
derivatives `u_t`, `u_x`, and `u_xx`. Assume that `u_t + Δu − λu ≥ 0` in `ℝ^{d+1}`. Then
`u ≤ 0`. In particular, if `u` is bounded and `u_t + Δu − λu = 0` in `ℝ^{d+1}`, then `±u ≤ 0`,
so that `u = 0`."

Here `λ > 0`. We assume that `u` is continuous and that the derivatives `u_t`, `D_i u` and
`D_i D_i u` exist (as derivatives along the lines `s ↦ z + s(1, 0)` and `s ↦ z + s(0, e_i)`);
continuity of the derivatives and the mixed derivatives are not needed.

The proof follows Krylov with the auxiliary function
`ζ(t, x) = cosh(εt) + Σ_i cosh(εx^i)`, `ε = min(1, λ/2)`, so that `ζ_t + Δζ ≤ λζ` and `ζ → ∞`.
Instead of `v = u/ζ` we consider `w = u − δζ` with small `δ > 0`: `w` attains its maximum at some
`z₀` with `w(z₀) > 0`, and there `0 ≤ u_t + Δu − λu ≤ δ(ζ_t + Δζ − λζ) − λw < 0`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open Filter Topology Set Metric

variable {d : ℕ}

/-- **Second-derivative test.** If `f' = df/ds` everywhere, `f'` has derivative `c` at `0`, and
`f` attains its maximum at `0`, then `c ≤ 0`. -/
theorem nonpos_of_hasDerivAt_of_isMax {f f' : ℝ → ℝ} {c : ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (hf' : HasDerivAt f' c 0) (hmax : ∀ s, f s ≤ f 0) :
    c ≤ 0 := by
  by_contra hc
  rw [not_le] at hc
  have hd : deriv f = f' := funext fun s => (hf s).deriv
  have h0 : f' 0 = 0 :=
    IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) (hf 0)
  have hmin : IsLocalMin f 0 := isLocalMin_of_deriv_deriv_pos
    (by rw [hd, hf'.deriv]; exact hc) (by rw [hd, h0]) (hf 0).continuousAt
  have hconst : ∀ᶠ s in 𝓝 (0 : ℝ), f s = f 0 :=
    hmin.mono fun s hs => le_antisymm (hmax s) hs
  have hzero : f' =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hconst.eventually_nhds] with s hs
    exact (hf s).unique ((hasDerivAt_const s (f 0)).congr_of_eventuallyEq hs)
  have := hf'.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  linarith

/-- A line derivative at `z + s • e`, read as the derivative of `r ↦ F (z + r • e)` at `s`. -/
theorem hasDerivAt_line_shift {F : ℝ × (Fin d → ℝ) → ℝ} {c : ℝ} {e z : ℝ × (Fin d → ℝ)}
    {s : ℝ} (h : HasDerivAt (fun r : ℝ => F ((z + s • e) + r • e)) c 0) :
    HasDerivAt (fun r : ℝ => F (z + r • e)) c s := by
  have h1 : HasDerivAt (fun r : ℝ => F ((z + s • e) + r • e)) c (s - s) := by rwa [sub_self]
  convert h1.comp_sub_const s s using 1
  funext r
  simp only [sub_smul]
  congr 1
  abel

theorem abs_le_two_mul_cosh (x : ℝ) : |x| ≤ 2 * Real.cosh x := by
  have h1 := Real.add_one_le_exp x
  have h2 := Real.add_one_le_exp (-x)
  have h3 := Real.exp_pos x
  have h4 := Real.exp_pos (-x)
  rw [Real.cosh_eq]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-! ### The auxiliary function `ζ` -/

/-- `ζ(t, x) = cosh(εt) + Σ_i cosh(εx^i)`. -/
noncomputable def zetaMP (ε : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  Real.cosh (ε * z.1) + ∑ j, Real.cosh (ε * z.2 j)

/-- The derivative of `ζ` along `e`. -/
noncomputable def zetaMP' (ε : ℝ) (e z : ℝ × (Fin d → ℝ)) : ℝ :=
  ε * Real.sinh (ε * z.1) * e.1 + ∑ j, ε * Real.sinh (ε * z.2 j) * e.2 j

/-- The second derivative of `ζ` along `e`. -/
noncomputable def zetaMP'' (ε : ℝ) (e z : ℝ × (Fin d → ℝ)) : ℝ :=
  ε * (ε * Real.cosh (ε * z.1) * e.1) * e.1 + ∑ j, ε * (ε * Real.cosh (ε * z.2 j) * e.2 j) * e.2 j

theorem hasDerivAt_comp_line {g g' : ℝ → ℝ} (hg : ∀ x, HasDerivAt g (g' x) x) (ε a b : ℝ) :
    HasDerivAt (fun s : ℝ => g (ε * (a + s * b))) (g' (ε * a) * (ε * b)) 0 := by
  have hl : HasDerivAt (fun s : ℝ => ε * (a + s * b)) (ε * b) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const b).const_add a |>.const_mul ε
  have := (hg (ε * (a + 0 * b))).comp (0 : ℝ) hl
  simpa [Function.comp_def] using this

theorem hasDerivAt_zetaMP (ε : ℝ) (e z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ => zetaMP ε (z + s • e)) (zetaMP' ε e z) 0 := by
  have h1 := hasDerivAt_comp_line Real.hasDerivAt_cosh ε z.1 e.1
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    hasDerivAt_comp_line Real.hasDerivAt_cosh ε (z.2 j) (e.2 j)
  convert h1.add h2 using 1
  · funext s
    simp [zetaMP, smul_eq_mul]
  · simp only [zetaMP']
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring

theorem hasDerivAt_zetaMP' (ε : ℝ) (e z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s : ℝ => zetaMP' ε e (z + s • e)) (zetaMP'' ε e z) 0 := by
  have h1 := (hasDerivAt_comp_line Real.hasDerivAt_sinh ε z.1 e.1).const_mul ε |>.mul_const e.1
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
    ((hasDerivAt_comp_line Real.hasDerivAt_sinh ε (z.2 j) (e.2 j)).const_mul ε).mul_const (e.2 j)
  convert h1.add h2 using 1
  · funext s
    simp [zetaMP', smul_eq_mul]
  · simp only [zetaMP'']
    congr 1
    · ring
    · exact Finset.sum_congr rfl fun j _ => by ring

theorem continuous_zetaMP (ε : ℝ) : Continuous (zetaMP (d := d) ε) := by
  unfold zetaMP
  fun_prop

theorem zetaMP'_dirT (ε : ℝ) (z : ℝ × (Fin d → ℝ)) :
    zetaMP' ε dirT z = ε * Real.sinh (ε * z.1) := by
  simp [zetaMP', dirT]

theorem sum_zetaMP''_dirX (ε : ℝ) (z : ℝ × (Fin d → ℝ)) :
    ∑ i, zetaMP'' ε (dirX i) z = ε ^ 2 * ∑ j, Real.cosh (ε * z.2 j) := by
  simp only [zetaMP'', dirX, mul_zero, Pi.single_apply, mul_ite, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte, zero_add, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem cosh_le_zetaMP (ε : ℝ) (z : ℝ × (Fin d → ℝ)) : Real.cosh (ε * z.1) ≤ zetaMP ε z := by
  have := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => (Real.cosh_pos (ε * z.2 j)).le
  unfold zetaMP
  linarith

theorem cosh_coord_le_zetaMP (ε : ℝ) (z : ℝ × (Fin d → ℝ)) (j : Fin d) :
    Real.cosh (ε * z.2 j) ≤ zetaMP ε z := by
  have h1 : Real.cosh (ε * z.2 j) ≤ ∑ k, Real.cosh (ε * z.2 k) :=
    Finset.single_le_sum (fun k _ => (Real.cosh_pos (ε * z.2 k)).le) (Finset.mem_univ j)
  have := Real.cosh_pos (ε * z.1)
  unfold zetaMP
  linarith

theorem zetaMP_pos (ε : ℝ) (z : ℝ × (Fin d → ℝ)) : 0 < zetaMP ε z :=
  (Real.cosh_pos _).trans_le (cosh_le_zetaMP ε z)

/-- `ζ_t + Δζ ≤ λζ` for `0 < ε ≤ 1`, `2ε ≤ λ`. -/
theorem zetaMP_super {ε lam : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hεl : 2 * ε ≤ lam)
    (z : ℝ × (Fin d → ℝ)) :
    zetaMP' ε dirT z + ∑ i, zetaMP'' ε (dirX i) z ≤ lam * zetaMP ε z := by
  rw [zetaMP'_dirT, sum_zetaMP''_dirX]
  have h1 := Real.sinh_lt_cosh (x := ε * z.1)
  have h2 := cosh_le_zetaMP ε z
  have h3 : ∑ j, Real.cosh (ε * z.2 j) ≤ zetaMP ε z := by
    have := Real.cosh_pos (ε * z.1)
    unfold zetaMP
    linarith
  have h4 : 0 ≤ ∑ j, Real.cosh (ε * z.2 j) :=
    Finset.sum_nonneg fun j _ => (Real.cosh_pos _).le
  have hz := zetaMP_pos ε z
  have h5 : ε * Real.sinh (ε * z.1) ≤ ε * zetaMP ε z := by nlinarith
  have h6 : ε ^ 2 * ∑ j, Real.cosh (ε * z.2 j) ≤ ε * zetaMP ε z := by
    have : ε ^ 2 ≤ ε := by nlinarith
    calc ε ^ 2 * ∑ j, Real.cosh (ε * z.2 j) ≤ ε * ∑ j, Real.cosh (ε * z.2 j) :=
          mul_le_mul_of_nonneg_right this h4
      _ ≤ ε * zetaMP ε z := mul_le_mul_of_nonneg_left h3 hε.le
  nlinarith

/-- Sublevel sets of `ζ` are bounded. -/
theorem isBounded_zetaMP_le {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    Bornology.IsBounded {z : ℝ × (Fin d → ℝ) | zetaMP ε z ≤ C} := by
  rw [isBounded_iff_forall_norm_le]
  refine ⟨2 * C / ε, fun z hz => ?_⟩
  have hb : ∀ a : ℝ, Real.cosh (ε * a) ≤ C → |a| ≤ 2 * C / ε := fun a ha => by
    rw [le_div_iff₀ hε]
    have := abs_le_two_mul_cosh (ε * a)
    rw [abs_mul, abs_of_pos hε] at this
    linarith
  have ht := hb _ ((cosh_le_zetaMP ε z).trans hz)
  have hx : ‖z.2‖ ≤ 2 * C / ε := by
    have h0 : 0 ≤ 2 * C / ε := (abs_nonneg _).trans ht
    refine (pi_norm_le_iff_of_nonneg h0).2 fun j => ?_
    rw [Real.norm_eq_abs]
    exact hb _ ((cosh_coord_le_zetaMP ε z j).trans hz)
  rw [Prod.norm_def, Real.norm_eq_abs]
  exact max_le ht hx

/-! ### The maximum principle -/

/-- **Krylov, Lemma 2.1.7 (p. 50), first assertion.** Let `λ > 0` and let `u` be a continuous
function on `ℝ^{d+1}`, bounded from above, with derivatives `u_t = ut`, `D_i u = ux i` and
`D_i D_i u = uxx i` (along the lines through each point in the directions `(1, 0)` and
`(0, e_i)`). If `u_t + Δu − λu ≥ 0` in `ℝ^{d+1}`, then `u ≤ 0`. -/
theorem krylov_lemma_2_1_7_line {lam : ℝ} (hlam : 0 < lam) {u ut : ℝ × (Fin d → ℝ) → ℝ}
    {ux uxx : Fin d → ℝ × (Fin d → ℝ) → ℝ} (hu : Continuous u) (hbdd : BddAbove (range u))
    (hut : ∀ z, HasDerivAt (fun s : ℝ => u (z + s • dirT)) (ut z) 0)
    (hux : ∀ z i, HasDerivAt (fun s : ℝ => u (z + s • dirX i)) (ux i z) 0)
    (huxx : ∀ z i, HasDerivAt (fun s : ℝ => ux i (z + s • dirX i)) (uxx i z) 0)
    (hsub : ∀ z, 0 ≤ ut z + ∑ i, uxx i z - lam * u z) (z : ℝ × (Fin d → ℝ)) : u z ≤ 0 := by
  by_contra hpos
  rw [not_le] at hpos
  obtain ⟨M, hM⟩ := hbdd
  have hM' : ∀ y, u y ≤ M := fun y => hM ⟨y, rfl⟩
  set ε : ℝ := min 1 (lam / 2) with hεdef
  have hε : 0 < ε := lt_min one_pos (by linarith)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεl : 2 * ε ≤ lam := by have := min_le_right 1 (lam / 2); linarith
  set ζ := zetaMP (d := d) ε with hζ
  have hζz : 0 < ζ z := zetaMP_pos ε z
  set δ : ℝ := u z / (2 * ζ z) with hδ
  have hδpos : 0 < δ := div_pos hpos (by positivity)
  set w : ℝ × (Fin d → ℝ) → ℝ := fun y => u y - δ * ζ y with hw
  have hwz : w z = u z / 2 := by
    simp only [hw, hδ]
    field_simp
    ring
  have hwc : Continuous w := hu.sub (continuous_const.mul (continuous_zetaMP ε))
  set K := {y | w z ≤ w y} with hK
  have hKc : IsCompact K := by
    refine isCompact_of_isClosed_isBounded (isClosed_le continuous_const hwc) ?_
    refine (isBounded_zetaMP_le (d := d) hε ((M - w z) / δ)).subset fun y hy => ?_
    change w z ≤ u y - δ * ζ y at hy
    change ζ y ≤ (M - w z) / δ
    rw [le_div_iff₀ hδpos]
    have := hM' y
    nlinarith
  obtain ⟨z0, hz0K, hz0⟩ := hKc.exists_isMaxOn ⟨z, show w z ≤ w z from le_rfl⟩ hwc.continuousOn
  have hmax : ∀ y, w y ≤ w z0 := fun y => by
    by_cases hy : y ∈ K
    · exact hz0 hy
    · exact (lt_of_not_ge hy).le.trans hz0K
  have hw0 : 0 < w z0 := by
    have : w z ≤ w z0 := hz0K
    linarith
  -- the time derivative vanishes at `z₀`
  have ht : ut z0 - δ * zetaMP' ε dirT z0 = 0 := by
    have hd := (hut z0).sub ((hasDerivAt_zetaMP ε dirT z0).const_mul δ)
    refine IsLocalMax.hasDerivAt_eq_zero (f := fun s : ℝ => w (z0 + s • dirT))
      (Filter.Eventually.of_forall fun s => ?_) hd
    simpa using hmax (z0 + s • dirT)
  -- the pure second spatial derivatives are nonpositive at `z₀`
  have hx : ∀ i, uxx i z0 - δ * zetaMP'' ε (dirX i) z0 ≤ 0 := fun i => by
    refine nonpos_of_hasDerivAt_of_isMax (f := fun s : ℝ => w (z0 + s • dirX i))
      (f' := fun s => ux i (z0 + s • dirX i) - δ * zetaMP' ε (dirX i) (z0 + s • dirX i))
      (fun s => ?_) ?_ fun s => by simpa using hmax (z0 + s • dirX i)
    · refine hasDerivAt_line_shift (F := w) ?_
      exact (hux _ i).sub ((hasDerivAt_zetaMP ε (dirX i) _).const_mul δ)
    · exact (huxx z0 i).fun_sub ((hasDerivAt_zetaMP' ε (dirX i) z0).const_mul δ)
  have hs := hsub z0
  have hsum : ∑ i, uxx i z0 ≤ δ * ∑ i, zetaMP'' ε (dirX i) z0 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => by linarith [hx i]
  have hsup := zetaMP_super (d := d) hε hε1 hεl z0
  have hu0 : u z0 = w z0 + δ * ζ z0 := by simp [hw]
  nlinarith

/-- **Krylov, Lemma 2.1.7 (p. 50), second assertion.** If `u` is bounded and
`u_t + Δu − λu = 0` in `ℝ^{d+1}` (`λ > 0`), then `u = 0`. -/
theorem krylov_lemma_2_1_7_eq_zero {lam : ℝ} (hlam : 0 < lam) {u ut : ℝ × (Fin d → ℝ) → ℝ}
    {ux uxx : Fin d → ℝ × (Fin d → ℝ) → ℝ} (hu : Continuous u) (hbdd : ∃ C, ∀ z, |u z| ≤ C)
    (hut : ∀ z, HasDerivAt (fun s : ℝ => u (z + s • dirT)) (ut z) 0)
    (hux : ∀ z i, HasDerivAt (fun s : ℝ => u (z + s • dirX i)) (ux i z) 0)
    (huxx : ∀ z i, HasDerivAt (fun s : ℝ => ux i (z + s • dirX i)) (uxx i z) 0)
    (heq : ∀ z, ut z + ∑ i, uxx i z - lam * u z = 0) (z : ℝ × (Fin d → ℝ)) : u z = 0 := by
  obtain ⟨C, hC⟩ := hbdd
  have h1 := krylov_lemma_2_1_7_line hlam hu ⟨C, by rintro _ ⟨y, rfl⟩; exact (abs_le.1 (hC y)).2⟩
    hut hux huxx (fun y => (heq y).ge) z
  have h2 := krylov_lemma_2_1_7_line (u := fun y => -u y) (ut := fun y => -ut y)
    (ux := fun i y => -ux i y) (uxx := fun i y => -uxx i y) hlam hu.neg
    ⟨C, by rintro _ ⟨y, rfl⟩; exact neg_le.1 (abs_le.1 (hC y)).1⟩
    (fun y => (hut y).neg) (fun y i => (hux y i).neg) (fun y i => (huxx y i).neg)
    (fun y => by
      have := heq y
      simp only [Finset.sum_neg_distrib]
      linarith) z
  linarith

end ReactionDiffusionLib.Krylov

end
