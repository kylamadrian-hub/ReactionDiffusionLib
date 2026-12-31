/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Eigen
import ReactionDiffusionLib.LamLou.Ch01.Lem1_3_5
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.W2nBridge
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.LamLou.Internal.StrongMax.SmoothW2p
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealPart

/-!
# Eigenvalues of (3.11) with real part at most `λ₁` (Lam–Lou, Theorem 3.2.5)

The first input of the uniform spectral gap of Lam–Lou, Theorem 3.2.5 (item 2): if `inf c_{kℓ} > 0`
(`k ≠ ℓ`) and `φ₁ > 0` on `Ω̄` is an eigenfunction for `λ₁ ∈ ℝ`, every eigenvalue `μ` of (3.11)
with `Re μ ≤ λ₁` equals `λ₁`.

This is the system form of the argument of Lam–Lou, (1.26)–(1.30)
(`PrincipalEigen.setting_eq_of_re_le`). For an eigenfunction `φ = u + i w` the quotients
`v_k = φ_k / φ_{1,k}` satisfy, with `K_k v = a_k^{ij} D_{ij} v + b̃_k^j D_j v`
(`b̃_k` the drift `tiltedDrift` of `φ_{1,k}`) and `ρ_{kℓ} = c_{kℓ} φ_{1,ℓ} / φ_{1,k}`,
`K_k v_k = (λ₁ − μ) v_k + ∑_ℓ ρ_{kℓ} (v_k − v_ℓ)`. Hence `Z_k = |v_k|²` satisfies
`K_k Z_k = 2 (λ₁ − Re μ) Z_k + 2 a_k(D v_k, D v_k) + ∑_ℓ ρ_{kℓ} (Z_k − Z_ℓ + |v_k − v_ℓ|²)`.
If `Z_{k₀}` attains `M = max_{k, Ω̄} Z_k`, then `M − Z_{k₀} ≥ 0` satisfies
`−K_{k₀}(M − Z_{k₀}) + (∑_ℓ |ρ_{k₀ℓ}|)(M − Z_{k₀}) ≥ 0`, and Lemma 1.3.5 gives `Z_{k₀} ≡ M`. Then
every term above vanishes: `Re μ = λ₁`, `D v_{k₀} = 0` and `v_ℓ = v_{k₀}` (`ρ_{k₀ℓ} > 0`), so the
equation of `v_{k₀}` reduces to `(Im μ) v_{k₀} = 0`, and `μ = λ₁`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch03Sys.sys_eq_of_re_le`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, (1.26)–(1.30), pp. 17–18; Lemma 1.3.5; Theorem 3.2.5, p. 64.
-/

public section

open MeasureTheory Filter Set
open scoped ENNReal NNReal

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

/-- The coupling terms after division by `φ_k`. -/
theorem coupling_identity {K : ℕ} (c f v : Fin K → ℝ) (φk vk : ℝ) (hφ : φk ≠ 0) :
    φk * ∑ l, c l * f l * φk⁻¹ * (vk - v l) = vk * ∑ l, c l * f l - ∑ l, c l * (f l * v l) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  field_simp

/-- The coupling terms of `K |v|²`. -/
theorem sum_coupling_sq {K : ℕ} (r x y : Fin K → ℝ) (a b : ℝ) :
    2 * a * ∑ l, r l * (a - x l) + 2 * b * ∑ l, r l * (b - y l) =
      ∑ l, r l * (2 * a * (a - x l) + 2 * b * (b - y l)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- **Eigenvalues of (3.11) with `Re μ ≤ λ₁`** (system form of Lam–Lou, (1.26)–(1.30)). Let
`c_{kℓ} > 0` in `Ω` for `k ≠ ℓ`, and `φ₁ > 0` on `Ω̄` an eigenfunction for `λ₁ ∈ ℝ`. Every
eigenvalue `μ` of (3.11) with `Re μ ≤ λ₁` equals `λ₁`. -/
theorem sys_eq_of_re_le
    (hset : ∀ k, IsObliqueEllipticSetting Ω (a k) (b k) (fun _ => 0) (p k) (p0 k))
    (hC : ContinuousOn C (closure Ω)) (hCpos : ∀ k l, k ≠ l → ∀ x ∈ Ω, 0 < C x k l)
    {lam1 : ℝ} {φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ1 : ∀ k, IsObliqueStrongSolution Ω (a k) (b k) (fun _ => 0) (p k) (p0 k) (φ1 k)
      (fun x => ∑ l, C x k l * φ1 l x + lam1 * φ1 k x))
    (hpos : ∀ k, ∀ x ∈ closure Ω, 0 < φ1 k x) {μ : ℂ}
    (hμ : IsSysEigenvalue Ω a b C p p0 μ) (hre : μ.re ≤ lam1) : μ = lam1 := by
  obtain ⟨u, w, ⟨k1, x₀, hx₀, hne0⟩, h⟩ := hμ
  have hΩo := setting_isOpen (hset k1)
  have hΩb := setting_isBounded (hset k1)
  have hΩm := hΩo.measurableSet
  set q : ℝ≥0∞ := ((N + 2 : ℕ) : ℝ≥0∞) with hq
  have hqN : (N : ℝ≥0∞) < q := lt_exponent N
  have hq1 : 1 < q := by rw [hq]; exact_mod_cast (by omega : 1 < N + 2)
  have hqt : q < ∞ := ENNReal.natCast_lt_top _
  choose huc Du D2u huW hDuc hueq hubc using fun k => (h k).1
  choose hwc Dw D2w hwW hDwc hweq hwbc using fun k => (h k).2
  choose hφc Dφ D2φ hφW hDφc hφeq hφbc using hφ1
  have hCe : ∀ k l, ContinuousOn (fun x => C x k l) (closure Ω) := fun k l =>
    (continuous_id.matrix_elem k l).comp_continuousOn hC
  have hne : ∀ k, ∀ x ∈ closure Ω, φ1 k x ≠ 0 := fun k x hx => (hpos k x hx).ne'
  have hhc : ∀ k, ContinuousOn (fun x => (φ1 k x)⁻¹) (closure Ω) := fun k =>
    (hφc k).inv₀ (hne k)
  choose Dv₁ D2v₁ hv1 hDv1c hDv1 using fun k => exists_quotient hΩo hΩb (huW k q hq1 hqt)
    (huc k) (hDuc k) (hφW k q hq1 hqt) (hφc k) (hDφc k) (hpos k)
  choose Dv₂ D2v₂ hv2 hDv2c hDv2 using fun k => exists_quotient hΩo hΩb (hwW k q hq1 hqt)
    (hwc k) (hDwc k) (hφW k q hq1 hqt) (hφc k) (hDφc k) (hpos k)
  set v₁ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => u k x * (φ1 k x)⁻¹ with hv₁
  set v₂ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => w k x * (φ1 k x)⁻¹ with hv₂
  have hv1c : ∀ k, ContinuousOn (v₁ k) (closure Ω) := fun k => (huc k).mul (hhc k)
  have hv2c : ∀ k, ContinuousOn (v₂ k) (closure Ω) := fun k => (hwc k).mul (hhc k)
  have hu' : ∀ k, ∀ x ∈ closure Ω, u k x = φ1 k x * v₁ k x := fun k x hx => by
    simp only [v₁]; field_simp [hne k x hx]
  have hw' : ∀ k, ∀ x ∈ closure Ω, w k x = φ1 k x * v₂ k x := fun k x hx => by
    simp only [v₂]; field_simp [hne k x hx]
  choose DZ D2Z hZ hDZc hDZ hD2Z using fun k =>
    exists_sq_add_sq hΩo hΩb (hv1 k) (hv1c k) (hDv1c k) (hv2 k) (hv2c k) (hDv2c k)
  set Z : Fin K → EuclideanSpace ℝ (Fin N) → ℝ := fun k x => v₁ k x * v₁ k x + v₂ k x * v₂ k x
    with hZdef
  have hZc : ∀ k, ContinuousOn (Z k) (closure Ω) := fun k =>
    ((hv1c k).mul (hv1c k)).add ((hv2c k).mul (hv2c k))
  set B := fun k => tiltedDrift (a k) (b k) (φ1 k) (Dφ k) with hB
  set ρ : Fin K → Fin K → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun k l x => C x k l * φ1 l x * (φ1 k x)⁻¹ with hρ
  -- the equations of the quotients
  have hK1 : ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
      strongOp (a k) (B k) (fun _ => 0) (v₁ k) (Dv₁ k) (D2v₁ k) x =
        (lam1 - μ.re) * v₁ k x + μ.im * v₂ k x + ∑ l, ρ k l x * (v₁ k x - v₁ l x) := by
    intro k
    have hA := strongOp_ae_eq_of_eq_mul (a := a k) (b := b k) (c := fun _ => 0) hΩo hΩb
      (huW k q hq1 hqt) (hφW k q hq1 hqt) (hv1 k) (hφc k) (hDφc k) (hv1c k) (hDv1c k)
      (fun x hx => hu' k x (subset_closure hx)) (fun x hx => hne k x (subset_closure hx))
    filter_upwards [hA, hueq k, hφeq k, ae_restrict_mem hΩm] with x hA hu hφ hx
    have hx' := subset_closure hx
    have hsu : ∑ l, C x k l * u l x = ∑ l, C x k l * (φ1 l x * v₁ l x) :=
      Finset.sum_congr rfl fun l _ => by rw [hu' l x hx']
    have hc : φ1 k x * ∑ l, ρ k l x * (v₁ k x - v₁ l x) =
        v₁ k x * ∑ l, C x k l * φ1 l x - ∑ l, C x k l * (φ1 l x * v₁ l x) :=
      coupling_identity (fun l => C x k l) (fun l => φ1 l x) (fun l => v₁ l x) (φ1 k x)
        (v₁ k x) (hne k x hx')
    apply mul_left_cancel₀ (hne k x hx')
    linear_combination -hA - hu + v₁ k x * hφ - μ.re * hu' k x hx' + μ.im * hw' k x hx' -
      hsu - hc
  have hK2 : ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
      strongOp (a k) (B k) (fun _ => 0) (v₂ k) (Dv₂ k) (D2v₂ k) x =
        -μ.im * v₁ k x + (lam1 - μ.re) * v₂ k x + ∑ l, ρ k l x * (v₂ k x - v₂ l x) := by
    intro k
    have hA := strongOp_ae_eq_of_eq_mul (a := a k) (b := b k) (c := fun _ => 0) hΩo hΩb
      (hwW k q hq1 hqt) (hφW k q hq1 hqt) (hv2 k) (hφc k) (hDφc k) (hv2c k) (hDv2c k)
      (fun x hx => hw' k x (subset_closure hx)) (fun x hx => hne k x (subset_closure hx))
    filter_upwards [hA, hweq k, hφeq k, ae_restrict_mem hΩm] with x hA hw hφ hx
    have hx' := subset_closure hx
    have hsw : ∑ l, C x k l * w l x = ∑ l, C x k l * (φ1 l x * v₂ l x) :=
      Finset.sum_congr rfl fun l _ => by rw [hw' l x hx']
    have hc : φ1 k x * ∑ l, ρ k l x * (v₂ k x - v₂ l x) =
        v₂ k x * ∑ l, C x k l * φ1 l x - ∑ l, C x k l * (φ1 l x * v₂ l x) :=
      coupling_identity (fun l => C x k l) (fun l => φ1 l x) (fun l => v₂ l x) (φ1 k x)
        (v₂ k x) (hne k x hx')
    apply mul_left_cancel₀ (hne k x hx')
    linear_combination -hA - hw + v₂ k x * hφ - μ.im * hu' k x hx' - μ.re * hw' k x hx' -
      hsw - hc
  -- `K_k |v_k|²`
  set Q : Fin K → (Fin N → EuclideanSpace ℝ (Fin N) → ℝ) → EuclideanSpace ℝ (Fin N) → ℝ :=
    fun k D x => ∑ i, ∑ j, a k x i j * D i x * D j x with hQ
  have hKZ : ∀ k, ∀ᵐ x ∂(volume.restrict Ω),
      strongOp (a k) (B k) (fun _ => 0) (Z k) (DZ k) (D2Z k) x =
        2 * (lam1 - μ.re) * Z k x + 2 * Q k (Dv₁ k) x + 2 * Q k (Dv₂ k) x +
          ∑ l, ρ k l x * (2 * v₁ k x * (v₁ k x - v₁ l x) + 2 * v₂ k x * (v₂ k x - v₂ l x)) := by
    intro k
    filter_upwards [hK1 k, hK2 k] with x h1 h2
    have e := sq_identity (a k x) (fun i => B k x i) (fun i => Dv₁ k i x) (fun i => Dv₂ k i x)
      (v₁ k x) (v₂ k x) (fun i j => D2v₁ k i j x) (fun i j => D2v₂ k i j x)
    have hs := sum_coupling_sq (fun l => ρ k l x) (fun l => v₁ l x) (fun l => v₂ l x)
      (v₁ k x) (v₂ k x)
    simp only [strongOp] at h1 h2 ⊢
    simp only [hDZ, hD2Z]
    rw [e, h1, h2]
    simp only [Z, Q]
    linear_combination hs
  -- the maximum of `Z` over components and `Ω̄`
  have hcl : IsCompact (closure Ω) := setting_isCompact_closure (hset k1)
  have hcne : (closure Ω).Nonempty := ⟨x₀, subset_closure hx₀⟩
  choose xm hxm hmax using fun k => hcl.exists_isMaxOn hcne (hZc k)
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_max_image Finset.univ (fun k => Z k (xm k))
    ⟨k1, Finset.mem_univ _⟩
  set M := Z k₀ (xm k₀) with hM
  have hZle : ∀ k, ∀ x ∈ closure Ω, Z k x ≤ M := fun k x hx =>
    (hmax k hx).trans (hk₀ k (Finset.mem_univ _))
  have hMpos : 0 < M := by
    have h0 : 0 < Z k1 x₀ := by
      have hφ0 := hne k1 x₀ (subset_closure hx₀)
      rcases hne0 with h | h
      · have : v₁ k1 x₀ ≠ 0 := by simp only [v₁]; exact mul_ne_zero h (inv_ne_zero hφ0)
        have := mul_self_pos.2 this
        have := mul_self_nonneg (v₂ k1 x₀)
        simp only [Z]; linarith
      · have : v₂ k1 x₀ ≠ 0 := by simp only [v₂]; exact mul_ne_zero h (inv_ne_zero hφ0)
        have := mul_self_pos.2 this
        have := mul_self_nonneg (v₁ k1 x₀)
        simp only [Z]; linarith
    exact h0.trans_le (hZle k1 x₀ (subset_closure hx₀))
  -- sign of the coupling terms
  have hterm : ∀ l, ∀ x ∈ Ω, 0 ≤ ρ k₀ l x * (2 * v₁ k₀ x * (v₁ k₀ x - v₁ l x) +
      2 * v₂ k₀ x * (v₂ k₀ x - v₂ l x)) + |ρ k₀ l x| * (M - Z k₀ x) := by
    intro l x hx
    have hZx : Z k₀ x ≤ M := hZle k₀ x (subset_closure hx)
    by_cases hl : l = k₀
    · simp only [hl, sub_self, mul_zero, add_zero, zero_add]
      exact mul_nonneg (abs_nonneg _) (by linarith)
    · have hρp : 0 < ρ k₀ l x := mul_pos (mul_pos (hCpos k₀ l (Ne.symm hl) x hx)
        (hpos l x (subset_closure hx))) (inv_pos.2 (hpos k₀ x (subset_closure hx)))
      rw [abs_of_pos hρp, ← mul_add]
      refine mul_nonneg hρp.le ?_
      have hZl : Z l x ≤ M := hZle l x (subset_closure hx)
      simp only [Z] at hZx hZl ⊢
      nlinarith [sq_nonneg (v₁ k₀ x - v₁ l x), sq_nonneg (v₂ k₀ x - v₂ l x)]
  obtain ⟨lam0, hlam0, hell⟩ := (hset k₀).2.2.2.2.1
  have hQnn : ∀ D : Fin N → EuclideanSpace ℝ (Fin N) → ℝ, ∀ x ∈ Ω,
      lam0 * ‖(WithLp.toLp 2 fun i => D i x : EuclideanSpace ℝ (Fin N))‖ ^ 2 ≤ Q k₀ D x :=
    fun D x hx => hell x hx _
  have hQ0 : ∀ D : Fin N → EuclideanSpace ℝ (Fin N) → ℝ, ∀ x ∈ Ω, 0 ≤ Q k₀ D x :=
    fun D x hx => le_trans (by positivity) (hQnn D x hx)
  -- Lemma 1.3.5 for `M − Z_{k₀}`, with the zero-order coefficient `−∑_ℓ |ρ_{k₀ℓ}|`
  have hρc : ∀ l, ContinuousOn (ρ k₀ l) (closure Ω) := fun l =>
    ((hCe k₀ l).mul (hφc l)).mul (hhc k₀)
  set cc : EuclideanSpace ℝ (Fin N) → ℝ := fun x => -∑ l, |ρ k₀ l x| with hcc
  have hccc : ContinuousOn cc (closure Ω) :=
    (continuousOn_finsetSum _ fun l _ => (hρc l).abs).neg
  have hsetK : IsObliqueEllipticSetting Ω (a k₀) (B k₀) cc (p k₀) (fun _ => 0) := by
    obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := setting_tilted (hset k₀) (hφc k₀) (hDφc k₀) (hpos k₀)
    exact ⟨h1, h2, h3, hccc, h5, h6, h7⟩
  have hW := GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.add_const
    (StrongMax.HasW2pWeakDerivs.const_mul (hZ k₀) (-1)) hΩb.measure_lt_top.ne M
  have hW0 := lamlou_lem_1_3_5 hsetK hqN hW
    (continuousOn_const.mul (hZc k₀) |>.add continuousOn_const)
    (fun i => continuousOn_const.mul (hDZc k₀ i))
    (fun x hx => by linarith [hZle k₀ x (subset_closure hx)])
    (by
      filter_upwards [hKZ k₀, ae_restrict_mem hΩm] with x hx hxΩ
      have h3 : 0 ≤ Z k₀ x := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
      have h4 : 0 ≤ (lam1 - μ.re) * Z k₀ x := mul_nonneg (by linarith) h3
      have h5 := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hterm l x hxΩ
      rw [Finset.sum_add_distrib, ← Finset.sum_mul] at h5
      have e : -strongOp (a k₀) (B k₀) cc (fun x => -1 * Z k₀ x + M)
          (fun i x => -1 * DZ k₀ i x) (fun i j x => -1 * D2Z k₀ i j x) x =
          strongOp (a k₀) (B k₀) (fun _ => 0) (Z k₀) (DZ k₀) (D2Z k₀) x +
            (∑ l, |ρ k₀ l x|) * (M - Z k₀ x) := by
        simp only [strongOp, hcc, zero_mul, add_zero, neg_one_mul, mul_neg,
          Finset.sum_neg_distrib]
        ring
      rw [e, hx]
      linarith [hQ0 (Dv₁ k₀) x hxΩ, hQ0 (Dv₂ k₀) x hxΩ])
    (fun x hx => by
      have hx' := frontier_subset_closure hx
      have hφx := hne k₀ x hx'
      have hb1 : ∑ i, p k₀ x i * Dv₁ k₀ i x = 0 := by
        have e : ∑ i, p k₀ x i * Dv₁ k₀ i x = (φ1 k₀ x)⁻¹ * ∑ i, p k₀ x i * Du k₀ i x -
            u k₀ x * (φ1 k₀ x)⁻¹ ^ 2 * ∑ i, p k₀ x i * Dφ k₀ i x := by
          simp only [hDv1, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : ∑ i, p k₀ x i * Du k₀ i x = -(p0 k₀ x * u k₀ x) := by
          linarith [hubc k₀ x hx]
        have h2 : ∑ i, p k₀ x i * Dφ k₀ i x = -(p0 k₀ x * φ1 k₀ x) := by
          linarith [hφbc k₀ x hx]
        rw [e, h1, h2]
        field_simp
        ring
      have hb2 : ∑ i, p k₀ x i * Dv₂ k₀ i x = 0 := by
        have e : ∑ i, p k₀ x i * Dv₂ k₀ i x = (φ1 k₀ x)⁻¹ * ∑ i, p k₀ x i * Dw k₀ i x -
            w k₀ x * (φ1 k₀ x)⁻¹ ^ 2 * ∑ i, p k₀ x i * Dφ k₀ i x := by
          simp only [hDv2, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        have h1 : ∑ i, p k₀ x i * Dw k₀ i x = -(p0 k₀ x * w k₀ x) := by
          linarith [hwbc k₀ x hx]
        have h2 : ∑ i, p k₀ x i * Dφ k₀ i x = -(p0 k₀ x * φ1 k₀ x) := by
          linarith [hφbc k₀ x hx]
        rw [e, h1, h2]
        field_simp
        ring
      have e : ∑ i, p k₀ x i * (-1 * DZ k₀ i x) + 0 * (-1 * Z k₀ x + M) =
          -(2 * v₁ k₀ x * ∑ i, p k₀ x i * Dv₁ k₀ i x +
            2 * v₂ k₀ x * ∑ i, p k₀ x i * Dv₂ k₀ i x) := by
        simp only [hDZ, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        simp only [zero_mul, add_zero]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [e, hb1, hb2]
      simp)
    (sInf_image_eq_zero (continuousOn_const.mul (hZc k₀) |>.add continuousOn_const)
      (fun x hx => by linarith [hZle k₀ x (subset_closure hx)]) (hxm k₀)
      (by simp only [M, Z]; ring))
  have hZM : ∀ x ∈ Ω, Z k₀ x = M := fun x hx => by
    have := hW0 x (subset_closure hx)
    change -1 * Z k₀ x + M = 0 at this
    linarith
  -- every term of `K_{k₀} Z_{k₀} = 0` vanishes
  have hKZ0 := strongOp_ae_eq_of_eqOn_const (a := a k₀) (b := B k₀) (c := fun _ => 0) hΩo hΩb
    (hZ k₀) hZM
  have hnb : (ae (volume.restrict Ω)).NeBot :=
    ae_restrict_neBot.2 (hΩo.measure_pos volume ⟨x₀, hx₀⟩).ne'
  have hall : ∀ᵐ x ∂(volume.restrict Ω), (lam1 - μ.re) * M = 0 ∧ Q k₀ (Dv₁ k₀) x = 0 ∧
      Q k₀ (Dv₂ k₀) x = 0 ∧ ∀ l, v₁ l x = v₁ k₀ x ∧ v₂ l x = v₂ k₀ x := by
    filter_upwards [hKZ k₀, hKZ0, ae_restrict_mem hΩm] with x h1 h2 hxΩ
    have hZx := hZM x hxΩ
    rw [h2, hZx] at h1
    have hT : ∀ l, 0 ≤ ρ k₀ l x * (2 * v₁ k₀ x * (v₁ k₀ x - v₁ l x) +
        2 * v₂ k₀ x * (v₂ k₀ x - v₂ l x)) := fun l => by
      have := hterm l x hxΩ
      rw [hZx, sub_self, mul_zero, add_zero] at this
      exact this
    have hS := Finset.sum_nonneg fun l (_ : l ∈ Finset.univ) => hT l
    have q1 := hQ0 (Dv₁ k₀) x hxΩ
    have q2 := hQ0 (Dv₂ k₀) x hxΩ
    have h4 : 0 ≤ (lam1 - μ.re) * M := mul_nonneg (by linarith) hMpos.le
    have hS0 : ∑ l, ρ k₀ l x * (2 * v₁ k₀ x * (v₁ k₀ x - v₁ l x) +
        2 * v₂ k₀ x * (v₂ k₀ x - v₂ l x)) = 0 := by linarith
    refine ⟨by linarith, by linarith, by linarith, fun l => ?_⟩
    by_cases hl : l = k₀
    · rw [hl]; exact ⟨rfl, rfl⟩
    have hl0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ => hT l).1 hS0 l (Finset.mem_univ _)
    have hρp : 0 < ρ k₀ l x := mul_pos (mul_pos (hCpos k₀ l (Ne.symm hl) x hxΩ)
      (hpos l x (subset_closure hxΩ))) (inv_pos.2 (hpos k₀ x (subset_closure hxΩ)))
    have hT0 := (mul_eq_zero.1 hl0).resolve_left hρp.ne'
    have hZl : Z l x ≤ M := hZle l x (subset_closure hxΩ)
    simp only [Z] at hZx hZl
    have hd : (v₁ k₀ x - v₁ l x) ^ 2 + (v₂ k₀ x - v₂ l x) ^ 2 ≤ 0 := by nlinarith
    have d1 : (v₁ k₀ x - v₁ l x) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (v₂ k₀ x - v₂ l x)]) (sq_nonneg _)
    have d2 : (v₂ k₀ x - v₂ l x) ^ 2 = 0 :=
      le_antisymm (by nlinarith [sq_nonneg (v₁ k₀ x - v₁ l x)]) (sq_nonneg _)
    exact ⟨(sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 d1)).symm,
      (sub_eq_zero.1 (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 d2)).symm⟩
  obtain ⟨x₁, hx₁, -, -⟩ := hall.exists
  have hreq : μ.re = lam1 := by
    rcases mul_eq_zero.1 hx₁ with h | h
    · linarith
    · exact absurd h hMpos.ne'
  -- `D v_{k₀} = 0` and `D² v_{k₀} = 0` a.e.
  have hD0 : ∀ (D : Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ᵐ x ∂(volume.restrict Ω), Q k₀ D x = 0) → ∀ i, D i =ᵐ[volume.restrict Ω] 0 := by
    intro D hD i
    filter_upwards [hD, ae_restrict_mem hΩm] with x hx hxΩ
    have h1 := hQnn D x hxΩ
    rw [hx] at h1
    have h2 : ‖(WithLp.toLp 2 fun i => D i x : EuclideanSpace ℝ (Fin N))‖ = 0 := by
      have := mul_nonpos_iff.1 (h1.trans_eq (by ring) : lam0 *
        ‖(WithLp.toLp 2 fun i => D i x : EuclideanSpace ℝ (Fin N))‖ ^ 2 ≤ 0)
      rcases this with ⟨-, h⟩ | ⟨h, -⟩
      · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 (le_antisymm h (by positivity))
      · exact absurd h (not_le.2 hlam0)
    have := congrArg (fun ξ : EuclideanSpace ℝ (Fin N) => ξ i) (norm_eq_zero.1 h2)
    simpa using this
  have hK0 : ∀ {v : EuclideanSpace ℝ (Fin N) → ℝ} {Dv : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
      {D2v : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}, HasW2pWeakDerivs Ω q v Dv D2v →
      (∀ i, Dv i =ᵐ[volume.restrict Ω] 0) →
      ∀ᵐ x ∂(volume.restrict Ω), strongOp (a k₀) (B k₀) (fun _ => 0) v Dv D2v x = 0 := by
    intro v Dv D2v hv hDv
    have hD2 : ∀ i j, D2v i j =ᵐ[volume.restrict Ω] 0 := fun i j =>
      ((hasWeakLineDerivOn_D2u (Ω := ⟨Ω, hΩo⟩) hv i j).congr_ae (hDv i)).ae_eq
        TauCeti.hasWeakLineDerivOn_zero
    filter_upwards [ae_all_iff.2 hDv, ae_all_iff.2 fun i => ae_all_iff.2 (hD2 i)] with x h1 h2
    simp [strongOp, h1, h2]
  have hv10 := hK0 (hv1 k₀) (hD0 (Dv₁ k₀) (hall.mono fun x hx => hx.2.1))
  have hv20 := hK0 (hv2 k₀) (hD0 (Dv₂ k₀) (hall.mono fun x hx => hx.2.2.1))
  have him : ∀ᵐ x ∂(volume.restrict Ω), μ.im * μ.im * M = 0 := by
    filter_upwards [hK1 k₀, hK2 k₀, hv10, hv20, hall, ae_restrict_mem hΩm] with
      x h1 h2 h3 h4 h5 hxΩ
    have hs1 : ∑ l, ρ k₀ l x * (v₁ k₀ x - v₁ l x) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [(h5.2.2.2 l).1, sub_self, mul_zero]
    have hs2 : ∑ l, ρ k₀ l x * (v₂ k₀ x - v₂ l x) = 0 :=
      Finset.sum_eq_zero fun l _ => by rw [(h5.2.2.2 l).2, sub_self, mul_zero]
    have e1 : μ.im * v₂ k₀ x = 0 := by
      linear_combination -h1 + h3 - hs1 + v₁ k₀ x * hreq
    have e2 : μ.im * v₁ k₀ x = 0 := by
      linear_combination h2 - h4 + hs2 - v₂ k₀ x * hreq
    rw [← hZM x hxΩ]
    simp only [Z]
    linear_combination (μ.im * v₁ k₀ x) * e2 + (μ.im * v₂ k₀ x) * e1
  obtain ⟨x₂, hx₂⟩ := him.exists
  have himz : μ.im = 0 := by
    rcases mul_eq_zero.1 hx₂ with h | h
    · exact mul_self_eq_zero.1 h
    · exact absurd h hMpos.ne'
  exact Complex.ext (by simp [hreq]) (by simp [himz])

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
