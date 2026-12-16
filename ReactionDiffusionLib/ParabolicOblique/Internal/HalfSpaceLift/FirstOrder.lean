/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.HalfSpaceLift.Kernels

/-!
# The half-space lift: first spatial derivatives

For `g : ℝ × ℝ^d → ℂ` of class `C¹` with compact support and a kernel `ψ`:
* `liftDP k ψ g j = P_ψ(∂_j g) − δ_{jk} (2 x_k P_{sψ}(∂_t g) + Σ_l P_{z_l ψ}(∂_l g))` is the
  derivative of `P_ψ g` along `e_j` (`hasDerivAt_liftMollify_line`), from
  `HalfSpaceLift.hasDerivAt_liftMollify_space` by expanding `Dg(p)(v_j)` (`integral_liftDir_eq`);
* `liftMult1 k λ z = χ(√λ x_k) + √λ x_k χ'(√λ x_k)` is the derivative of
  `x_k χ(√λ x_k)` in `x_k` (`hasDerivAt_liftMult_line`);
* `liftWx k ψ λ g j = δ_{jk} liftMult1 · P_ψ g + liftMult · liftDP j` is the derivative of the lift
  `w = x_k χ(√λ x_k) P_ψ g` along `e_j` (`hasDerivAt_liftW_line`), at every point.

## References

* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, Graduate
  Studies in Mathematics 96, AMS, 2008 (Sobolev spaces `W^{1,2}_p`, Chapter 2).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

open MeasureTheory Filter Topology Set
open scoped ENNReal

variable {d : ℕ}

/-- Kronecker delta `δ_{jk} = (e_j)_k`. -/
def kr (j k : Fin d) : ℝ := (Pi.single j (1 : ℝ) : Fin d → ℝ) k

/-- The time derivative `∂_t h`. -/
noncomputable def dTc (h : ℝ × (Fin d → ℝ) → ℂ) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ h z (1, 0)

/-- The spatial derivative `∂_l h`. -/
noncomputable def dXc (h : ℝ × (Fin d → ℝ) → ℂ) (l : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  fderiv ℝ h z (0, Pi.single l 1)

/-- The kernel `s ψ(s, z)`. -/
def sKer (ψ : ℝ × (Fin d → ℝ) → ℝ) (q : ℝ × (Fin d → ℝ)) : ℝ := q.1 * ψ q

/-- The kernel `z_l ψ(s, z)`. -/
def zKer (ψ : ℝ × (Fin d → ℝ) → ℝ) (l : Fin d) (q : ℝ × (Fin d → ℝ)) : ℝ := q.2 l * ψ q

/-- `D_j P_ψ g = P_ψ(∂_j g) − δ_{jk} (2 x_k P_{sψ}(∂_t g) + Σ_l P_{z_l ψ}(∂_l g))`. -/
noncomputable def liftDP (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (g : ℝ × (Fin d → ℝ) → ℂ)
    (j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  liftMollify k ψ (dXc g j) z - (kr j k : ℂ) * (2 * (z.2 k : ℂ) *
    liftMollify k (sKer ψ) (dTc g) z + ∑ l, liftMollify k (zKer ψ l) (dXc g l) z)

theorem continuous_dTc {h : ℝ × (Fin d → ℝ) → ℂ} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h)
    (hn : 1 ≤ n) : Continuous (dTc h) :=
  (hh.continuous_fderiv (by exact (zero_lt_one.trans_le hn).ne')).clm_apply continuous_const

theorem continuous_dXc {h : ℝ × (Fin d → ℝ) → ℂ} {n : WithTop ℕ∞} (hh : ContDiff ℝ n h)
    (hn : 1 ≤ n) (l : Fin d) : Continuous (dXc h l) :=
  (hh.continuous_fderiv (by exact (zero_lt_one.trans_le hn).ne')).clm_apply continuous_const

/-- `Dh(p)(a, v) = a ∂_t h(p) + Σ_l v_l ∂_l h(p)`. -/
theorem fderiv_apply_eq_sum (h : ℝ × (Fin d → ℝ) → ℂ) (p : ℝ × (Fin d → ℝ)) (a : ℝ)
    (v : Fin d → ℝ) :
    fderiv ℝ h p (a, v) = (a : ℂ) * dTc h p + ∑ l, (v l : ℂ) * dXc h l p := by
  have hv : ((a, v) : ℝ × (Fin d → ℝ)) =
      a • ((1 : ℝ), (0 : Fin d → ℝ)) + ∑ l, v l • ((0 : ℝ), (Pi.single l 1 : Fin d → ℝ)) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, zero_add, Prod.snd_sum]
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_add, map_sum, map_smul]
  simp only [map_smul, Complex.real_smul, dTc, dXc]

theorem sum_single_mul (j : Fin d) (f : Fin d → ℂ) :
    ∑ l, ((Pi.single j (1 : ℝ) : Fin d → ℝ) l : ℂ) * f l = f j := by
  rw [Finset.sum_eq_single j (fun l _ hl => by simp [hl])
    (fun h => absurd (Finset.mem_univ j) h)]
  simp

/-- Expansion of the integrand of `HalfSpaceLift.hasDerivAt_liftMollify_space`. -/
theorem integral_liftDir_eq (k j : Fin d) {ψ : ℝ × (Fin d → ℝ) → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ} (hg : ContDiff ℝ 1 g)
    (z : ℝ × (Fin d → ℝ)) :
    ∫ q, fderiv ℝ g (liftPt k q z) (liftDir k j z.2 q) * (ψ q : ℂ) = liftDP k ψ g j z := by
  have hT := continuous_dTc hg le_rfl
  have hX := continuous_dXc hg le_rfl
  have hs : Continuous (sKer ψ) := continuous_fst.mul hψ
  have hsc : HasCompactSupport (sKer ψ) := hψc.mul_left
  have hz : ∀ l, Continuous (zKer ψ l) := fun l =>
    ((continuous_apply l).comp continuous_snd).mul hψ
  have hzc : ∀ l, HasCompactSupport (zKer ψ l) := fun l => hψc.mul_left
  have hpt : ∀ q, fderiv ℝ g (liftPt k q z) (liftDir k j z.2 q) * (ψ q : ℂ) =
      dXc g j (liftPt k q z) * (ψ q : ℂ) - (kr j k : ℂ) * (2 * (z.2 k : ℂ) *
        (dTc g (liftPt k q z) * (sKer ψ q : ℂ)) +
        ∑ l, dXc g l (liftPt k q z) * (zKer ψ l q : ℂ)) := fun q => by
    rw [liftDir, fderiv_apply_eq_sum]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul,
      sub_mul, Finset.sum_sub_distrib, sum_single_mul, sKer, zKer, kr, Complex.ofReal_neg]
    set c : ℂ := (((Pi.single j (1 : ℝ) : Fin d → ℝ) k : ℝ) : ℂ)
    set p := liftPt k q z
    have e1 : ∑ x, c * ↑(q.2 x) * dXc g x p = c * ∑ x, dXc g x p * ↑(q.2 x) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun x _ => by ring
    have e2 : ∑ x, dXc g x p * (↑(q.2 x) * ↑(ψ q)) = (∑ x, dXc g x p * ↑(q.2 x)) * ↑(ψ q) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun x _ => by ring
    rw [e1, e2]
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_sub (integrable_liftMollify_integrand k hψ hψc (hX j) z), integral_const_mul,
    integral_add, integral_const_mul, integral_finsetSum]
  · rfl
  · exact fun l _ => integrable_liftMollify_integrand k (hz l) (hzc l) (hX l) z
  · exact (integrable_liftMollify_integrand k hs hsc hT z).const_mul _
  · exact integrable_finsetSum _ fun l _ =>
      integrable_liftMollify_integrand k (hz l) (hzc l) (hX l) z
  · refine (((integrable_liftMollify_integrand k hs hsc hT z).const_mul _).add
      (integrable_finsetSum _ fun l _ =>
        integrable_liftMollify_integrand k (hz l) (hzc l) (hX l) z)).const_mul _

/-- The derivative of `P_ψ g` along `e_j`, at every point. -/
theorem hasDerivAt_liftMollify_line (k j : Fin d) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftMollify k ψ g (z.1, Function.update z.2 j s))
      (liftDP k ψ g j z) (z.2 j) := by
  have := hasDerivAt_liftMollify_space k j hψ hψc hg hgc z.1 z.2
  rwa [integral_liftDir_eq k j hψ hψc hg] at this

/-- `χ'`. -/
noncomputable def liftCut1 (s : ℝ) : ℝ := deriv liftCut s

/-- `χ''`. -/
noncomputable def liftCut2 (s : ℝ) : ℝ := deriv liftCut1 s

theorem hasDerivAt_liftCut (s : ℝ) : HasDerivAt liftCut (liftCut1 s) s :=
  (contDiff_liftCut.differentiable (by simp) s).hasDerivAt

theorem contDiff_liftCut1 : ContDiff ℝ (⊤ : ℕ∞) liftCut1 :=
  contDiff_infty_iff_deriv.1 contDiff_liftCut |>.2

theorem hasDerivAt_liftCut1 (s : ℝ) : HasDerivAt liftCut1 (liftCut2 s) s :=
  (contDiff_liftCut1.differentiable (by simp) s).hasDerivAt

/-- `m₁(x_k) = χ(√λ x_k) + √λ x_k χ'(√λ x_k)`, the `x_k`-derivative of `x_k χ(√λ x_k)`. -/
noncomputable def liftMult1 (k : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  liftCut (Real.sqrt lam * z.2 k) + Real.sqrt lam * z.2 k * liftCut1 (Real.sqrt lam * z.2 k)

/-- `m₂(x_k) = 2 √λ χ'(√λ x_k) + λ x_k χ''(√λ x_k)`, the `x_k`-derivative of `m₁`. -/
noncomputable def liftMult2 (k : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  2 * Real.sqrt lam * liftCut1 (Real.sqrt lam * z.2 k) +
    Real.sqrt lam * Real.sqrt lam * z.2 k * liftCut2 (Real.sqrt lam * z.2 k)

theorem hasDerivAt_coord_line (k j : Fin d) (x : Fin d → ℝ) (s : ℝ) :
    HasDerivAt (fun s => Function.update x j s k) (kr j k) s :=
  hasDerivAt_pi.1 (hasDerivAt_update x j s) k

/-- The multiplier `x_k χ(√λ x_k)` along `e_j`. -/
theorem hasDerivAt_liftMult_line (k j : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftMult k lam (z.1, Function.update z.2 j s))
      (kr j k * liftMult1 k lam z) (z.2 j) := by
  have hc := hasDerivAt_coord_line k j z.2 (z.2 j)
  have h1 := (hasDerivAt_liftCut (Real.sqrt lam * z.2 k)).comp_of_eq (z.2 j)
    (hc.const_mul (Real.sqrt lam)) (by simp)
  have h2 := hc.mul h1
  refine h2.congr_deriv ?_
  simp only [liftMult1, Function.update_eq_self, Function.comp_apply]
  ring

/-- `m₁` along `e_j`. -/
theorem hasDerivAt_liftMult1_line (k j : Fin d) (lam : ℝ) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftMult1 k lam (z.1, Function.update z.2 j s))
      (kr j k * liftMult2 k lam z) (z.2 j) := by
  have hc := hasDerivAt_coord_line k j z.2 (z.2 j)
  have hs := hc.const_mul (Real.sqrt lam)
  have h1 := (hasDerivAt_liftCut (Real.sqrt lam * z.2 k)).comp_of_eq (z.2 j) hs (by simp)
  have h2 := (hasDerivAt_liftCut1 (Real.sqrt lam * z.2 k)).comp_of_eq (z.2 j) hs (by simp)
  have h3 := h1.add (hs.mul h2)
  refine h3.congr_deriv ?_
  simp only [liftMult2, Function.update_eq_self, Function.comp_apply]
  ring

/-- The first spatial derivatives of the lift:
`D_j w = δ_{jk} m₁ P_ψ g + x_k χ(√λ x_k) D_j P_ψ g`. -/
noncomputable def liftWx (k : Fin d) (ψ : ℝ × (Fin d → ℝ) → ℝ) (lam : ℝ)
    (g : ℝ × (Fin d → ℝ) → ℂ) (j : Fin d) (z : ℝ × (Fin d → ℝ)) : ℂ :=
  (kr j k : ℂ) * (liftMult1 k lam z : ℂ) * liftMollify k ψ g z +
    (liftMult k lam z : ℂ) * liftDP k ψ g j z

/-- `D_j w = liftWx`, at every point. -/
theorem hasDerivAt_liftW_line (k j : Fin d) (lam : ℝ) {ψ : ℝ × (Fin d → ℝ) → ℝ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) {g : ℝ × (Fin d → ℝ) → ℂ}
    (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) (z : ℝ × (Fin d → ℝ)) :
    HasDerivAt (fun s => liftW k ψ lam g (z.1, Function.update z.2 j s))
      (liftWx k ψ lam g j z) (z.2 j) := by
  have hm := (hasDerivAt_liftMult_line k j lam z).ofReal_comp
  have hP := hasDerivAt_liftMollify_line k j hψ hψc hg hgc z
  have h := hm.mul hP
  simp only [Function.update_eq_self] at h
  refine h.congr_deriv ?_
  simp only [liftWx]
  push_cast
  ring

end ReactionDiffusionLib.ParabolicOblique.HalfSpaceLift

end
