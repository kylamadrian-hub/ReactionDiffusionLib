/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Shift
public import ReactionDiffusionLib.Krylov.Internal.Ch02.SliceFourier

/-!
# The `L_p` dissipativity of `∂_t + L`: algebra, line derivatives, supports

Infrastructure for the estimate `λ‖u‖_{L_p(ℝ^{d+1}_T)} ≤ ‖Lu + u_t − λu‖_{L_p(ℝ^{d+1}_T)}` used in
Krylov, GSM 96, proof of Theorem 4.3.8 (p. 110: "by Lemma 2.2.11 [...] (9)"). Krylov obtains it
from the integral representation of Lemma 2.2.11; here it is proved by testing the equation with
`(|u|² + ε)^{(p−2)/2} u`, `ε > 0`, and letting `ε ↓ 0`.

* `quad_inner_nonneg`: for a symmetric nonnegative `a` and `1 < p`,
  `W a^{ij}⟨ξ_i, ξ_j⟩ + (p − 2) a^{ij}⟨η, ξ_i⟩⟨η, ξ_j⟩ ≥ 0` whenever `|η|² ≤ W` (real inner
  product on `ℂ`); this is the pointwise sign of `a^{ij} ⟨D_i u, D_j((|u|² + ε)^{(p−2)/2} u)⟩`.
* derivatives along lines of `(|φ|² + ε)^q`, `(|φ|² + ε)^q φ` and `(|φ|² + ε)^{p/2}/p`;
* the derivatives of a `C^{1,2}(Ω̄)` function vanish where the function vanishes near the point.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ComplexConjugate

variable {d : ℕ}

/-! ### The pointwise algebra -/

/-- `q(αX + βY) + q(βX − αY) = (α² + β²)(q(X) + q(Y))` for the quadratic form of a matrix. -/
theorem quad_rotate (A : Matrix (Fin d) (Fin d) ℝ) (X Y : Fin d → ℝ) (α β : ℝ) :
    (∑ i, ∑ j, A i j * (α * X i + β * Y i) * (α * X j + β * Y j)) +
        ∑ i, ∑ j, A i j * (β * X i - α * Y i) * (β * X j - α * Y j) =
      (α ^ 2 + β ^ 2) * ((∑ i, ∑ j, A i j * X i * X j) + ∑ i, ∑ j, A i j * Y i * Y j) := by
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- The pointwise sign of `a^{ij}⟨D_i u, D_j((|u|² + ε)^{(p−2)/2} u)⟩` (up to the positive factor
`(|u|² + ε)^{(p−4)/2}`), `1 < p`. -/
theorem quad_inner_nonneg (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : ∀ ξ : Fin d → ℝ, 0 ≤ ∑ i, ∑ j, A i j * ξ i * ξ j) (η : ℂ) (ξ : Fin d → ℂ) {W p : ℝ}
    (hW : ‖η‖ ^ 2 ≤ W) (hp : 1 < p) :
    0 ≤ W * (∑ i, ∑ j, A i j * inner ℝ (ξ i) (ξ j)) +
      (p - 2) * ∑ i, ∑ j, A i j * inner ℝ η (ξ i) * inner ℝ η (ξ j) := by
  set X : Fin d → ℝ := fun i => (ξ i).re
  set Y : Fin d → ℝ := fun i => (ξ i).im
  have hin : ∀ i j, inner ℝ (ξ i) (ξ j) = X i * X j + Y i * Y j := fun i j => by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, X, Y]; ring
  have hin2 : ∀ i, inner ℝ η (ξ i) = η.re * X i + η.im * Y i := fun i => by
    simp only [Complex.inner, Complex.mul_re, Complex.conj_re, Complex.conj_im, X, Y]; ring
  have hQ : (∑ i, ∑ j, A i j * inner ℝ (ξ i) (ξ j)) =
      (∑ i, ∑ j, A i j * X i * X j) + ∑ i, ∑ j, A i j * Y i * Y j := by
    simp only [hin, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hR : (∑ i, ∑ j, A i j * inner ℝ η (ξ i) * inner ℝ η (ξ j)) =
      ∑ i, ∑ j, A i j * (η.re * X i + η.im * Y i) * (η.re * X j + η.im * Y j) := by
    simp only [hin2]
  have hrot := quad_rotate A X Y η.re η.im
  have hη : η.re ^ 2 + η.im ^ 2 = ‖η‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have h1 := hA X
  have h2 := hA Y
  have h3 := hA fun i => η.re * X i + η.im * Y i
  have h4 := hA fun i => η.im * X i - η.re * Y i
  rw [hQ, hR]
  rw [hη] at hrot
  set Qs := (∑ i, ∑ j, A i j * X i * X j) + ∑ i, ∑ j, A i j * Y i * Y j
  set Rq := ∑ i, ∑ j, A i j * (η.re * X i + η.im * Y i) * (η.re * X j + η.im * Y j)
  have hQs : 0 ≤ Qs := add_nonneg h1 h2
  have hRle : Rq ≤ W * Qs := by
    have : Rq ≤ ‖η‖ ^ 2 * Qs := by linarith
    exact this.trans (mul_le_mul_of_nonneg_right hW hQs)
  rcases le_or_gt 2 p with h2p | h2p
  · nlinarith
  · nlinarith

/-! ### Derivatives along a line -/

section Line

variable {φ : ℝ → ℂ} {φ' : ℂ} {s : ℝ}

theorem hasDerivAt_wgt (hφ : HasDerivAt φ φ' s) {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    HasDerivAt (fun s => (‖φ s‖ ^ 2 + ε) ^ q)
      (q * (‖φ s‖ ^ 2 + ε) ^ (q - 1) * (2 * inner ℝ (φ s) φ')) s := by
  have h := (hφ.norm_sq.add_const ε).rpow_const (p := q) (Or.inl (by positivity))
  convert h using 1
  ring

theorem hasDerivAt_wgt_smul (hφ : HasDerivAt φ φ' s) {ε : ℝ} (hε : 0 < ε) (q : ℝ) :
    HasDerivAt (fun s => (‖φ s‖ ^ 2 + ε) ^ q • φ s)
      ((‖φ s‖ ^ 2 + ε) ^ q • φ' +
        (q * (‖φ s‖ ^ 2 + ε) ^ (q - 1) * (2 * inner ℝ (φ s) φ')) • φ s) s :=
  (hasDerivAt_wgt hφ hε q).smul hφ

theorem hasDerivAt_psi (hφ : HasDerivAt φ φ' s) {ε : ℝ} (hε : 0 < ε) {p : ℝ} (hp : 0 < p) :
    HasDerivAt (fun s => (‖φ s‖ ^ 2 + ε) ^ (p / 2) / p)
      ((‖φ s‖ ^ 2 + ε) ^ ((p - 2) / 2) * inner ℝ (φ s) φ') s := by
  have h := (hasDerivAt_wgt hφ hε (p / 2)).div_const p
  convert h using 1
  rw [show p / 2 - 1 = (p - 2) / 2 by ring]
  field_simp

end Line

/-! ### Derivatives vanish where the function vanishes -/

section Vanish

variable {T : WithBot ℝ} {v vt : ℝ × (Fin d → ℝ) → ℂ} {vx : Fin d → ℝ × (Fin d → ℝ) → ℂ}
  {vxx : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {R : ℝ}

theorem eventually_lt_norm_update (z : ℝ × (Fin d → ℝ)) (i : Fin d)
    (hz : R < |z.1| + ‖z.2‖) :
    ∀ᶠ s in 𝓝 (z.2 i), R < |z.1| + ‖Function.update z.2 i s‖ := by
  have hc : Continuous fun s : ℝ => |z.1| + ‖Function.update z.2 i s‖ := by fun_prop
  exact (isOpen_lt continuous_const hc).mem_nhds (x := z.2 i)
    (show R < |z.1| + ‖Function.update z.2 i (z.2 i)‖ by simpa using hz)

theorem _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.vt_eq_zero
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx)
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) {z : ℝ × (Fin d → ℝ)} (hzΩ : z ∈ halfSpace d T)
    (hz : R < |z.1| + ‖z.2‖) : vt z = 0 := by
  have h0 : HasDerivAt (fun s : ℝ => v (s, z.2)) 0 z.1 := by
    refine (hasDerivAt_const z.1 (0 : ℂ)).congr_of_eventuallyEq ?_
    have hc : Continuous fun s : ℝ => |s| + ‖z.2‖ := by fun_prop
    filter_upwards [(isOpen_lt continuous_const hc).mem_nhds (x := z.1) hz] with s hs
    exact hR (s, z.2) hs
  exact (hv.1 z hzΩ).unique h0

theorem _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.vx_eq_zero
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx)
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) (i : Fin d) {z : ℝ × (Fin d → ℝ)}
    (hzΩ : z ∈ halfSpace d T) (hz : R < |z.1| + ‖z.2‖) : vx i z = 0 := by
  have h0 : HasDerivAt (fun s : ℝ => v (z.1, Function.update z.2 i s)) 0 (z.2 i) := by
    refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_norm_update z i hz] with s hs
    exact hR _ hs
  exact (hv.2.1 i z hzΩ).unique h0

theorem _root_.ReactionDiffusionLib.Krylov.IsC12BarWitness.vxx_eq_zero
    (hv : IsC12BarWitness (halfSpace d T) v vt vx vxx)
    (hR : ∀ z, R < |z.1| + ‖z.2‖ → v z = 0) (i j : Fin d) {z : ℝ × (Fin d → ℝ)}
    (hzΩ : z ∈ halfSpace d T) (hz : R < |z.1| + ‖z.2‖) : vxx i j z = 0 := by
  have h0 : HasDerivAt (fun s : ℝ => vx i (z.1, Function.update z.2 j s)) 0 (z.2 j) := by
    refine (hasDerivAt_const _ (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_norm_update z j hz] with s hs
    exact hv.vx_eq_zero hR i hzΩ hs
  exact (hv.2.2.1 i j z hzΩ).unique h0

end Vanish

end ReactionDiffusionLib.Krylov.Ch04b

end
