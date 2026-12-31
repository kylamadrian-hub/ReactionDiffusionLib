/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Coeff
public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Weight
public import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Expand
public import ReactionDiffusionLib.LamLou.Ch04.IsDivNormalizedFloquetBundle
import ReactionDiffusionLib.LamLou.Internal.Ch04Harnack.Moduli
import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.C21Mul
import ReactionDiffusionLib.LamLou.Internal.Ch01Gen.C21

/-!
# Harnack inequality for the Floquet bundle `φ` (Lam–Lou, Theorem 4.2.2(1), internal)

Route (differs from the book's): `v = e^{−kρ} φ` (`ρ` from `exists_rho`, `k` large) solves a
non-divergence equation `v_t − a^{ij} D_{ij} v − B^i D_i v − C v = 0` in `Ω × ℝ` whose coefficients
are continuous on `Ω̄ × ℝ` and bounded (`phi_eq`; `B`, `C` from the continuous derivative fields of
`a`, `b`, not from `fderiv`), and the oblique condition `D v(q) + q⁰ v = 0` on `∂Ω × ℝ` with the
rescaled conormal `q` and `q⁰ ≥ 0` (`phi_bc`, `q0_nonneg`). Then `slice_harnack'` applies to `v`,
and `φ = e^{kρ} v` with `e^{±kρ}` bounded on `Ω̄` (`phi_harnack`).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

open Set Filter Topology Metric TauCeti.PDE ReactionDiffusionLib.ParabolicEmbedding
open scoped RealInnerProductSpace

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `e_i`, the `i`-th standard basis vector. -/
local notation "𝐞" i => EuclideanSpace.single i (1 : ℝ)

/-- The drift `b̃^j = Σ_i ∂_i a^{ij} − b^j` of (4.15), from the derivative fields `Da`. -/
@[expose] noncomputable def driftF (Da : Fin N → Fin N → E × ℝ → E →L[ℝ] ℝ) (b : E × ℝ → E)
    (X : E × ℝ) : E :=
  ∑ j, (∑ i, Da i j X (𝐞 i) - b X j) • (𝐞 j)

/-- The zeroth-order coefficient `−Σ_i ∂_i b^i + c + H` of (4.15)–(4.18), from the fields `Db`. -/
@[expose] noncomputable def zerothF (Db : Fin N → E × ℝ → E →L[ℝ] ℝ) (c : E × ℝ → ℝ) (H : ℝ → ℝ)
    (X : E × ℝ) : ℝ :=
  -∑ i, Db i X (𝐞 i) + c X + H X.2

/-- The drift after `φ = w v`. -/
@[expose] noncomputable def wDrift (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (B : E × ℝ → E)
    (w : E → ℝ) (X : E × ℝ) : E :=
  weightDrift (fun y => a (y, X.2)) (fun y => B (y, X.2)) w X.1

/-- The zeroth-order coefficient after `φ = w v`. -/
@[expose] noncomputable def wZeroth (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (B : E × ℝ → E)
    (C : E × ℝ → ℝ) (w : E → ℝ) (X : E × ℝ) : ℝ :=
  weightZeroth (fun y => a (y, X.2)) (fun y => B (y, X.2)) (fun y => C (y, X.2)) w X.1

/-- The boundary coefficient `q⁰ = |Dρ| P − Σ_i ∂_iρ b^i + k Dρ(q)`. -/
@[expose] noncomputable def q0F (ρ : E → ℝ) (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    (P : E × ℝ → ℝ) (k : ℝ) (X : E × ℝ) : ℝ :=
  ‖fderiv ℝ ρ X.1‖ * P X - ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * b X i +
    k * fderiv ℝ ρ X.1 (conormal ρ a X)

/-- **The equation of `v = e^{−kρ} φ`.** -/
theorem phi_eq {Ω : Set E} (hΩo : IsOpen Ω) {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : E × ℝ → E} {c φ : E × ℝ → ℝ} {H : ℝ → ℝ}
    {Da : Fin N → Fin N → E × ℝ → E →L[ℝ] ℝ} {Db : Fin N → E × ℝ → E →L[ℝ] ℝ}
    {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) (k : ℝ) (hφ : IsC21On (Ω ×ˢ univ) φ)
    {X : E × ℝ} (hX : X ∈ Ω ×ˢ (univ : Set ℝ))
    (hDa : ∀ i j, HasFDerivAt (fun y => a (y, X.2) i j) (Da i j X) X.1)
    (hDb : ∀ i, HasFDerivAt (fun y => b (y, X.2) i) (Db i X) X.1)
    (hdiv : divParabolicOp a b φ X = c X * φ X + H X.2 * φ X) :
    parabolicOp a (wDrift a (driftF Da b) (fun x => Real.exp (k * ρ x)))
      (wZeroth a (driftF Da b) (zerothF Db c H) (fun x => Real.exp (k * ρ x)))
      (fun Y => Real.exp (-(k * ρ Y.1)) * φ Y) X = 0 := by
  set w : E → ℝ := fun x => Real.exp (k * ρ x) with hw
  set v : E × ℝ → ℝ := fun Y => Real.exp (-(k * ρ Y.1)) * φ Y with hv
  have hwC : ContDiff ℝ 2 w := (contDiff_const.mul hρ).exp
  have hζC : ContDiff ℝ 2 fun x => Real.exp (-(k * ρ x)) := (contDiff_const.mul hρ).neg.exp
  have hvC : IsC21On (Ω ×ˢ univ) v := Ch01Lim.IsC21On.space_mul hφ hζC
  have hφeq : φ = fun Y => w Y.1 * v Y := by
    funext Y
    simp only [hw, hv, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  have h1 := divParabolicOp_eq (a := a) (b := b) (φ := φ) (X := X)
    (fun i j => (hDa i j).differentiableAt) (fun i => (hDb i).differentiableAt)
    (Ch01Gen.IsC21On.differentiableAt_slice hφ hX)
    (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hφ hX)
  have hd1 : divDrift a b X = driftF Da b X := by
    simp only [divDrift, driftF, fun i j => (hDa i j).fderiv]
  have hd2 : divZeroth b X = -∑ i, Db i X (𝐞 i) := by
    simp only [divZeroth, fun i => (hDb i).fderiv]
  have h2 : parabolicOp a (divDrift a b) (divZeroth b) φ X =
      parabolicOp a (driftF Da b) (zerothF Db c H) φ X + (c X + H X.2) * φ X := by
    rw [parabolicOp_apply_eq, parabolicOp_apply_eq, hd1, hd2, zerothF]
    ring
  have h3 : parabolicOp a (driftF Da b) (zerothF Db c H) φ X = 0 := by linarith
  have hw0 : w X.1 ≠ 0 := (Real.exp_pos _).ne'
  have hvd : ∀ᶠ y in 𝓝 X.1, DifferentiableAt ℝ (fun z => v (z, X.2)) y := by
    filter_upwards [hΩo.mem_nhds hX.1] with y hy
    exact Ch01Gen.IsC21On.differentiableAt_slice hvC (X := (y, X.2)) ⟨hy, mem_univ _⟩
  have h4 := parabolicOp_mul (a := a) (b := driftF Da b) (c := zerothF Db c H) (w := w)
    (v := v) (X := X) hw0
    (Eventually.of_forall fun y => (hwC.differentiable (by norm_num)) y) hvd
    ((hwC.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) X.1)
    (Ch01Gen.IsC21On.differentiableAt_fderiv_slice hvC hX)
  rw [← hφeq, h3] at h4
  exact (mul_eq_zero.1 h4.symm).resolve_left hw0

/-- **The boundary condition of `v = e^{−kρ} φ`.** -/
theorem phi_bc {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {p0 P φ : E × ℝ → ℝ}
    {Dφ : E × ℝ → E →L[ℝ] ℝ} {ρ : E → ℝ} (hρ : ContDiff ℝ 2 ρ) (k : ℝ) {X : E × ℝ}
    (hX : X.1 ∈ frontier Ω) {s : ℝ} (hs : 0 ≤ s)
    (hv : ∀ v, fderiv ℝ ρ X.1 v = s * ⟪v, -inwardUnitNormal Ω X.1⟫) (hP : P X = p0 X)
    (hbc : ∑ i, (-inwardUnitNormal Ω X.1) i *
        (∑ j, a X i j * Dφ X (EuclideanSpace.single j 1) - b X i * φ X) + p0 X * φ X = 0) :
    (Real.exp (-(k * ρ X.1)) • Dφ X + φ X • fderiv ℝ (fun x => Real.exp (-(k * ρ x))) X.1)
        (conormal ρ a X) + q0F ρ a b P k X * (Real.exp (-(k * ρ X.1)) * φ X) = 0 := by
  set w : E → ℝ := fun x => Real.exp (k * ρ x) with hw
  set ζ : E → ℝ := fun x => Real.exp (-(k * ρ x)) with hζ
  set n := -inwardUnitNormal Ω X.1 with hn
  have hwd : ∀ x, HasFDerivAt w (Real.exp (k * ρ x) • (k • fderiv ℝ ρ x)) x := fun x =>
    (((hρ.differentiable (by norm_num)) x).hasFDerivAt.const_mul k).exp
  have hζd : ∀ x, HasFDerivAt ζ (Real.exp (-(k * ρ x)) • -(k • fderiv ℝ ρ x)) x := fun x =>
    (((hρ.differentiable (by norm_num)) x).hasFDerivAt.const_mul k).neg.exp
  have hwz : w X.1 * ζ X.1 = 1 := by
    simp only [hw, hζ, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hprod : ∀ u : E, w X.1 * fderiv ℝ ζ X.1 u + ζ X.1 * fderiv ℝ w X.1 u = 0 := fun u => by
    rw [(hζd X.1).fderiv, (hwd X.1).fderiv]
    simp only [hw, hζ, smul_apply, neg_apply, smul_eq_mul]
    have : Real.exp (k * ρ X.1) * Real.exp (-(k * ρ X.1)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linear_combination (-(k * fderiv ℝ ρ X.1 u) + k * fderiv ℝ ρ X.1 u) * this
  have hw0 : w X.1 ≠ 0 := (Real.exp_pos _).ne'
  have hD : Dφ X = w X.1 • (ζ X.1 • Dφ X + φ X • fderiv ℝ ζ X.1) +
      (ζ X.1 * φ X) • fderiv ℝ w X.1 := by
    ext u
    simp only [add_apply, smul_apply, smul_eq_mul]
    linear_combination (-(Dφ X u)) * hwz - φ X * hprod u
  have hφ : φ X = w X.1 * (ζ X.1 * φ X) := by rw [← mul_assoc, hwz, one_mul]
  have hb := boundary_mul (A := a X) (B := b X) (n := n) (p0 := p0 X) (φ := φ X) (w := w X.1)
    (v := ζ X.1 * φ X) (Dφ := Dφ X) (Dw := fderiv ℝ w X.1)
    (Dv := ζ X.1 • Dφ X + φ X • fderiv ℝ ζ X.1) hw0 hφ hD hbc
  set p : E := ∑ j, (∑ i, n i * a X i j) • (𝐞 j) with hp
  have hq : conormal ρ a X = s • p := conormal_eq_smul hv
  have hwp : (w X.1)⁻¹ * fderiv ℝ w X.1 p = k * fderiv ℝ ρ X.1 p := by
    rw [(hwd X.1).fderiv]
    simp only [hw, smul_apply, smul_eq_mul]
    field_simp
  have hsum : ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * b X i = s * ∑ i, n i * b X i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [fderiv_single_eq hv i]; ring
  have hq0 : q0F ρ a b P k X = s * (p0 X - ∑ i, n i * b X i +
      (w X.1)⁻¹ * fderiv ℝ w X.1 p) := by
    rw [q0F, norm_fderiv_eq hΩ hX hs hv, hP, hsum, hwp, hq, map_smul, smul_eq_mul]
    ring
  rw [hq0, hq, map_smul, smul_eq_mul]
  have : s * ((ζ X.1 • Dφ X + φ X • fderiv ℝ ζ X.1) p + (p0 X - ∑ i, n i * b X i +
      (w X.1)⁻¹ * fderiv ℝ w X.1 p) * (ζ X.1 * φ X)) = 0 := by rw [hb, mul_zero]
  rw [← this]
  ring

/-- **`q⁰ ≥ 0` on `∂Ω`** for `k ≥ N M_b / (s₀ λ)`. -/
theorem q0_nonneg {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E} {p0 P : E × ℝ → ℝ} {ρ : E → ℝ}
    {k Mb lam s₀ : ℝ} {X : E × ℝ} (hX : X.1 ∈ frontier Ω) {s : ℝ} (hs : s₀ ≤ s)
    (hs₀ : 0 < s₀) (hlam : 0 < lam)
    (hv : ∀ v, fderiv ℝ ρ X.1 v = s * ⟪v, -inwardUnitNormal Ω X.1⟫) (hP : P X = p0 X)
    (hp0 : 0 ≤ p0 X) (hMb : ∀ i, |b X i| ≤ Mb)
    (hell : ∀ ξ : E, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j)
    (hk : (N : ℝ) * Mb ≤ k * (s₀ * lam)) (hk0 : 0 ≤ k) :
    0 ≤ q0F ρ a b P k X := by
  set n := -inwardUnitNormal Ω X.1 with hn
  have hs0 : 0 ≤ s := hs₀.le.trans hs
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_neg, norm_inwardUnitNormal_eq_one hΩ hX]
  have hsum : ∑ i, fderiv ℝ ρ X.1 (𝐞 i) * b X i ≤ s * ((N : ℝ) * Mb) := by
    have : ∀ i ∈ Finset.univ, fderiv ℝ ρ X.1 (𝐞 i) * b X i ≤ s * Mb := fun i _ => by
      rw [fderiv_single_eq hv i, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hs0
      calc n i * b X i ≤ |n i * b X i| := le_abs_self _
        _ = |n i| * |b X i| := abs_mul _ _
        _ ≤ 1 * Mb := mul_le_mul ((abs_apply_le_norm n i).trans hn1.le) (hMb i)
            (abs_nonneg _) zero_le_one
        _ = Mb := one_mul _
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ]
    ring
  have hin := le_inner_conormal hΩ (a := a) hX hs hs₀.le hlam.le hv hell
  have h3 : fderiv ℝ ρ X.1 (conormal ρ a X) = s * ⟪conormal ρ a X, n⟫ := hv _
  rw [q0F, norm_fderiv_eq hΩ hX hs0 hv, hP, h3]
  have h4 : s * (k * (s₀ * lam)) ≤ k * (s * ⟪conormal ρ a X, n⟫) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hin hs0) hk0
  have h5 : s * ((N : ℝ) * Mb) ≤ s * (k * (s₀ * lam)) := mul_le_mul_of_nonneg_left hk hs0
  nlinarith [mul_nonneg hs0 hp0]

end ReactionDiffusionLib.LamLou.Internal.Ch04Harnack

end
