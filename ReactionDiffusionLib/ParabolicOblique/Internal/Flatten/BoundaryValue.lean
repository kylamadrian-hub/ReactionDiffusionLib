/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FiniteTime
public import ReactionDiffusionLib.ParabolicOblique.Internal.Assembly.FunctionSpaces

/-!
# Replacing boundary coefficients by their boundary values

Flattening layer of the bounded-domain assembly. On `Q_T = {t > T, y_k > 0}` the boundary
condition `Σ_i β^i D_i v + γ v = g` (in the sense `W̊^{0,1}_p(Q_T)`) is unchanged if the
coefficients are replaced by their values on `{y_k = 0}`, `β̂(t, y) = β(t, y − y_k e_k)`
(`bdryVal`), provided they are continuous, bounded and Lipschitz in `y`: the difference
`(β − β̂) D_i v` has a factor vanishing linearly at `y_k = 0`, hence lies in `W̊^{0,1}_p(Q_T)`
(`Assembly.isW01pZero_lipschitz_mul_neumannCyl`). Main result: `isW01pZero_bdryVal`.

## References

- N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, AMS GSM 96,
  2008, Definition 2.2.1.
- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 7.5 (traces of functions vanishing at the boundary).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.HalfSpaceNeumann
open scoped ENNReal NNReal

variable {d : ℕ}

/-- The boundary value `ĉ(t, y) = c(t, y with y_k = 0)`. -/
def bdryVal (k : Fin d) (c : ℝ × (Fin d → ℝ) → ℝ) (z : ℝ × (Fin d → ℝ)) : ℝ :=
  c (z.1, Function.update z.2 k 0)

theorem norm_update_sub_update_le (k : Fin d) (x y : Fin d → ℝ) :
    ‖Function.update x k 0 - Function.update y k 0‖ ≤ ‖x - y‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun l => ?_
  by_cases hl : l = k
  · subst hl; simp
  · simp only [Pi.sub_apply, Function.update_of_ne hl]
    exact norm_le_pi_norm (x - y) l

theorem IsW01pZero.finset_sum {p : ℝ≥0∞} {Q : Set (ℝ × (Fin d → ℝ))} {ι : Type*}
    (s : Finset ι) {h : ι → ℝ × (Fin d → ℝ) → ℂ} (hh : ∀ i ∈ s, IsW01pZero p Q (h i)) :
    IsW01pZero p Q fun z => ∑ i ∈ s, h i z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Assembly.isW01pZero_zero p Q
  | insert a s ha ih =>
    have e : (fun z => ∑ i ∈ insert a s, h i z) = h a + fun z => ∑ i ∈ s, h i z := by
      funext z; simp [Finset.sum_insert ha]
    rw [e]
    exact (hh a (Finset.mem_insert_self a s)).add'
      (ih fun i hi => hh i (Finset.mem_insert_of_mem hi))

/-- `(c − ĉ) w ∈ W̊^{0,1}_p(Q_T)` for `w` with a first-order smooth approximation. -/
theorem isW01pZero_sub_bdryVal_mul {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {w : ℝ × (Fin d → ℝ) → ℂ} {wx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hw : MemLp w p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (hwx : ∀ i, MemLp (wx i) p (volume.restrict (neumannCyl k (T : WithBot ℝ))))
    (happ : ∃ φ : ℕ → ℝ × (Fin d → ℝ) → ℂ,
      (∀ n, ContDiff ℝ (⊤ : ℕ∞) (φ n) ∧ HasCompactSupport (φ n)) ∧
      Tendsto (fun n => eLpNorm (φ n - w) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => eLpNorm (fun z => fderiv ℝ (φ n) z (0, Pi.single i 1) - wx i z) p
        (volume.restrict (neumannCyl k (T : WithBot ℝ)))) atTop (𝓝 0))
    {c : ℝ × (Fin d → ℝ) → ℝ} (hc : Continuous c) {K L : ℝ} (hK : ∀ z, |c z| ≤ K)
    (hL0 : 0 ≤ L) (hL : ∀ t (x y : Fin d → ℝ), |c (t, x) - c (t, y)| ≤ L * ‖x - y‖) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ((c z - bdryVal k c z : ℝ) : ℂ) * w z := by
  obtain ⟨φ, hφ, hφw, hφwx⟩ := happ
  have hcu : Continuous fun z : ℝ × (Fin d → ℝ) => bdryVal k c z :=
    hc.comp (continuous_fst.prodMk (continuous_snd.update k continuous_const))
  refine Assembly.isW01pZero_lipschitz_mul_neumannCyl k T hp1 hp hw hwx (fun n => (hφ n).1)
    (fun n => (hφ n).2) hφw hφwx (hc.sub hcu) (K := K + K)
    (fun z => (abs_sub _ _).trans (add_le_add (hK z) (hK _))) (by linarith : 0 ≤ L + L)
    (fun t x y => ?_) fun t x hx => ?_
  · simp only [bdryVal]
    calc |c (t, x) - c (t, Function.update x k 0) - (c (t, y) - c (t, Function.update y k 0))|
        = |(c (t, x) - c (t, y)) - (c (t, Function.update x k 0) -
            c (t, Function.update y k 0))| := by ring_nf
      _ ≤ |c (t, x) - c (t, y)| + |c (t, Function.update x k 0) -
            c (t, Function.update y k 0)| := abs_sub _ _
      _ ≤ L * ‖x - y‖ + L * ‖x - y‖ := add_le_add (hL t x y)
            ((hL t _ _).trans (mul_le_mul_of_nonneg_left (norm_update_sub_update_le k x y) hL0))
      _ = (L + L) * ‖x - y‖ := by ring
  · have : Function.update x k 0 = x := by rw [← hx]; exact Function.update_eq_self k x
    simp [bdryVal, this]

/-- **Boundary values of the coefficients (Lemma W on `Q_T`).** If
`Σ_i β^i D_i v + γ v − g ∈ W̊^{0,1}_p(Q_T)` with coefficients continuous, bounded and Lipschitz
in `y`, then the same holds with `β^i`, `γ` replaced by their boundary values
`bdryVal k β^i`, `bdryVal k γ`. -/
theorem isW01pZero_bdryVal {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hp : p ≠ ∞) (k : Fin d) (T : ℝ)
    {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
    {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ}
    (hv : IsW12pSobolev p (neumannCyl k (T : WithBot ℝ)) v vt vx vxx)
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ} {γ : ℝ × (Fin d → ℝ) → ℝ} {K L : ℝ}
    (hβc : ∀ i, Continuous (β i)) (hβK : ∀ i z, |β i z| ≤ K)
    (hβL : ∀ i t (x y : Fin d → ℝ), |β i (t, x) - β i (t, y)| ≤ L * ‖x - y‖)
    (hγc : Continuous γ) (hγK : ∀ z, |γ z| ≤ K)
    (hγL : ∀ t (x y : Fin d → ℝ), |γ (t, x) - γ (t, y)| ≤ L * ‖x - y‖) (hL0 : 0 ≤ L)
    {g : ℝ × (Fin d → ℝ) → ℂ}
    (hB : IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (β i z : ℂ) * vx i z + (γ z : ℂ) * v z - g z) :
    IsW01pZero p (neumannCyl k (T : WithBot ℝ))
      fun z => ∑ i, (bdryVal k (β i) z : ℂ) * vx i z + (bdryVal k γ z : ℂ) * v z - g z := by
  have h1 : IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z =>
      ∑ i, ((β i z - bdryVal k (β i) z : ℝ) : ℂ) * vx i z :=
    IsW01pZero.finset_sum _ fun i _ => isW01pZero_sub_bdryVal_mul hp1 hp k T (hv.2.2.1 i)
      (fun j => hv.2.2.2.1 i j) (Assembly.IsW12pSobolev.exists_smooth_seq_dx_neumannCyl hp1 hp
        T hv i) (hβc i) (hβK i) hL0 (hβL i)
  have h2 : IsW01pZero p (neumannCyl k (T : WithBot ℝ)) fun z =>
      ((γ z - bdryVal k γ z : ℝ) : ℂ) * v z :=
    isW01pZero_sub_bdryVal_mul hp1 hp k T hv.1 hv.2.2.1
      (Assembly.IsW12pSobolev.exists_smooth_seq_neumannCyl hp1 hp T hv) hγc hγK hL0 hγL
  have H := hB.sub (h1.add' h2)
  refine H.congr_ae (Eventually.of_forall fun z => ?_)
  simp only [Pi.sub_apply, Pi.add_apply, Complex.ofReal_sub]
  rw [← sub_eq_zero]
  simp only [sub_mul, Finset.sum_sub_distrib]
  ring

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
