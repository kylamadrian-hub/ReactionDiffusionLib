/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.LMPAlgebra
public import PaperLib.Analysis.NonlinearParabolicRegularity.EvansKrylov.ParabolicABP
import TauCeti.Analysis.InnerProductSpace.SquaredDistance

/-!
# The localized subsolution on the parabolic contact set (internal)

Input for the parabolic Aleksandrov–Bakelman–Pucci–Krylov–Tso estimate
(`TauCeti.PDE.parabolic_abp_measure`, vendored from PaperLib) in the proof of the local maximum
principle (Lam–Lou, Theorem 1.2.7). For a classical subsolution
`u_t − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c u ≤ g` on `B_R(c) × (t₁, t₁ + R²]` and the localized function
`v = cutoffV c R t₁ j u` with `v ≤ M`, at every point of the parabolic upper contact set of `v`
where `v > 0`:
`v_t − (aˢʸᵐ)ⁱʲ ∂ᵢ∂ⱼ v ≤ g⁺ + A R⁻² M^{j/(j+1)} (u⁺)^{1/(j+1)}`.

* `symmPart`, `sum_symmPart_mul_of_isSymm`, `sum_symmPart_quad`: symmetrization of the
  coefficient matrix (the ABP estimate asks for symmetric coefficients).
* `uniformlyEllipticOn_of_bounds'`: Tau Ceti's uniform ellipticity from a lower bound and bounded
  entries.
* `contact_pde_le`: the inequality above.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Theorem 9.20, pp. 244–246.
* K. Tso, *On an Aleksandrov–Bakel'man type maximum principle for second-order parabolic
  equations*, Comm. Partial Differential Equations **10** (1985), 543–553.
-/

public section

noncomputable section

open InnerProductSpace Matrix Metric MeasureTheory Set TauCeti TauCeti.PDE Function
open scoped RealInnerProductSpace

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

variable {n : ℕ}

/-- The symmetric part `(A + Aᵀ)/2`. -/
def symmPart (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i k => (A i k + A k i) / 2

theorem symmPart_isSymm (A : Matrix (Fin n) (Fin n) ℝ) : (symmPart A).IsSymm := by
  ext i k
  simp only [symmPart, transpose_apply]
  ring

/-- Against a symmetric matrix the symmetric part acts as the matrix. -/
theorem sum_symmPart_mul_of_isSymm (A H : Matrix (Fin n) (Fin n) ℝ) (hH : H.IsSymm) :
    ∑ i, ∑ k, symmPart A i k * H i k = ∑ i, ∑ k, A i k * H i k := by
  have h : ∑ i, ∑ k, A k i * H i k = ∑ i, ∑ k, A i k * H i k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    rw [show H k i = H i k from by simpa using congrFun (congrFun hH i) k]
  simp only [symmPart, add_div, add_mul, Finset.sum_add_distrib]
  have e : ∀ i k, A i k / 2 * H i k = (A i k * H i k) / 2 := fun i k => by ring
  have e' : ∀ i k, A k i / 2 * H i k = (A k i * H i k) / 2 := fun i k => by ring
  simp only [e, e', ← Finset.sum_div, h]
  ring

/-- The quadratic form of the symmetric part. -/
theorem sum_symmPart_quad (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ∑ k, symmPart A i k * ξ i * ξ k = ∑ i, ∑ k, A i k * ξ i * ξ k := by
  have hH : (of fun i k => ξ i * ξ k : Matrix (Fin n) (Fin n) ℝ).IsSymm := by
    ext i k; simp [mul_comm]
  have := sum_symmPart_mul_of_isSymm A _ hH
  simpa [mul_assoc] using this

/-- The quadratic form of a matrix in coordinates. -/
theorem toQuadraticForm'_eq_sum' (A : Matrix (Fin n) (Fin n) ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    A.toQuadraticForm' ξ = ∑ i, ∑ j, A i j * ξ i * ξ j := by
  simp only [Matrix.toQuadraticForm'_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Uniform ellipticity in the sense of Tau Ceti** from a lower bound and bounded entries. -/
theorem uniformlyEllipticOn_of_bounds' {B : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ} {lam M : ℝ} (hlam : 0 < lam)
    (hell : ∀ x ∈ B, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a x i j * ξ i * ξ j)
    (hM : ∀ x ∈ B, ∀ i j, |a x i j| ≤ M) :
    UniformlyEllipticOn B a lam (max lam (∑ _i : Fin n, ∑ _j : Fin n, M)) := by
  refine UniformlyEllipticOn.of_bounds hlam (le_max_left _ _) (fun x hx ξ => ?_)
    (fun x hx η ξ => ?_)
  · rw [toQuadraticForm'_eq_sum']
    exact hell x hx ξ
  · rw [← matrixBilinearForm_apply, ← Real.norm_eq_abs]
    refine ((matrixBilinearForm (a x)).le_opNorm₂ η ξ).trans ?_
    gcongr
    refine (norm_matrixBilinearForm_le_sum_abs (a x)).trans ((Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hM x hx i j).trans (le_max_right _ _))

/-- The cutoff vanishes on the sphere. -/
theorem cutoffV_sphere {c : EuclideanSpace ℝ (Fin n)} {R t₁ : ℝ} (hR : 0 < R) (j : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ sphere c R)
    (t : ℝ) : cutoffV c R t₁ j u x t = 0 := by
  have : 1 - ‖x - c‖ ^ 2 / R ^ 2 = 0 := by
    rw [mem_sphere_iff_norm.mp hx, div_self (by positivity), sub_self]
  simp [cutoffV, this]

/-- The cutoff vanishes at the bottom `t = t₁`. -/
theorem cutoffV_bottom {c : EuclideanSpace ℝ (Fin n)} {R t₁ : ℝ} (j : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cutoffV c R t₁ j u x t₁ = 0 := by
  simp [cutoffV]

/-- `v = (s ζ²)^{j+1} u`. -/
theorem cutoffV_eq {c : EuclideanSpace ℝ (Fin n)} {R t₁ : ℝ} (j : ℕ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    cutoffV c R t₁ j u x t =
      ((t - t₁) / R ^ 2 * (1 - ‖x - c‖ ^ 2 / R ^ 2) ^ 2) ^ (j + 1) * u x t := by
  simp only [cutoffV, mul_pow, ← pow_mul]
  ring_nf

/-- Joint smoothness of the cutoff. -/
theorem contDiffAt_cutoffV {c : EuclideanSpace ℝ (Fin n)} {R t₁ : ℝ} (j : ℕ)
    {u : EuclideanSpace ℝ (Fin n) → ℝ → ℝ} {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hu : ContDiffAt ℝ 2 (uncurry u) z) : ContDiffAt ℝ 2 (uncurry (cutoffV c R t₁ j u)) z := by
  have h1 : ContDiffAt ℝ 2 (fun z : EuclideanSpace ℝ (Fin n) × ℝ => ((z.2 - t₁) / R ^ 2) ^ (j + 1))
      z := ((contDiffAt_snd.sub contDiffAt_const).div_const _).pow _
  have h2 : ContDiffAt ℝ 2
      (fun z : EuclideanSpace ℝ (Fin n) × ℝ => (1 - ‖z.1 - c‖ ^ 2 / R ^ 2) ^ (2 * j + 2)) z :=
    (((contDiff_one_sub_norm_sq_sub_div c R).comp contDiff_fst).pow _).contDiffAt
  exact h1.mul (h2.mul hu)

/-- **The localized subsolution on the contact set.** Let `u` be `C²` near
`B̄_R(c) × [t₁, t₁ + R²]` with `u_t − aⁱʲ ∂ᵢ∂ⱼu − bⁱ ∂ᵢu − c' u ≤ g` on
`B_R(c) × (t₁, t₁ + R²]`, `λ‖ξ‖² ≤ aξ·ξ`, `|aᵢⱼ| ≤ Λ`, `‖b‖ ≤ β`, `|c'| ≤ γ₀`,
`max λ (n² Λ) + β R + γ₀ R² ≤ Λ'`, and let `v = cutoffV c R t₁ j u ≤ M` on the closed cylinder.
At a point `z` of the parabolic upper contact set of `v` with `v z > 0`:
`v_t − (aˢʸᵐ)ⁱʲ ∂ᵢ∂ⱼ v − ⟪0, ∇v⟫ ≤ g⁺ + A R⁻² M^{j/(j+1)} (u⁺)^{1/(j+1)}`,
`A = 2 (2j + 2)(8j + 12 + n) Λ' + j + 1`. -/
theorem contact_pde_le (hn : 0 < n) {lam Λ β γ₀ Λ' R t₁ M : ℝ} (hlam : 0 < lam) (j : ℕ)
    {c : EuclideanSpace ℝ (Fin n)} {u g cc : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {a : EuclideanSpace ℝ (Fin n) → ℝ → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hΛ' : max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ) + β * R + γ₀ * R ^ 2 ≤ Λ')
    (hu : ∀ z ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2), ContDiffAt ℝ 2 (uncurry u) z)
    (hell : ∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2), ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a z.1 z.2 i k * ξ i * ξ k)
    (hbd : ∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2),
      (∀ i k, |a z.1 z.2 i k| ≤ Λ) ∧ ‖b z.1 z.2‖ ≤ β ∧ |cc z.1 z.2| ≤ γ₀)
    (hpde : ∀ z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2), deriv (u z.1) z.2 -
        ∑ i, ∑ k, a z.1 z.2 i k * fderiv ℝ (fderiv ℝ (fun x => u x z.2)) z.1
          (EuclideanSpace.single i 1) (EuclideanSpace.single k 1) -
        ∑ i, b z.1 z.2 i * fderiv ℝ (fun x => u x z.2) z.1 (EuclideanSpace.single i 1) -
        cc z.1 z.2 * u z.1 z.2 ≤ g z.1 z.2)
    (hM : ∀ z ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2), cutoffV c R t₁ j u z.1 z.2 ≤ M)
    {z : EuclideanSpace ℝ (Fin n) × ℝ}
    (hz : z ∈ parabolicUpperContactSet (cutoffV c R t₁ j u) c R t₁ (t₁ + R ^ 2) ∩
      {z | 0 < cutoffV c R t₁ j u z.1 z.2}) :
    deriv (cutoffV c R t₁ j u z.1) z.2 -
        (∑ i, ∑ k, symmPart (a z.1 z.2) i k *
          hessianMatrix (fun y ↦ cutoffV c R t₁ j u y z.2) z.1 i k) -
        ⟪(0 : EuclideanSpace ℝ (Fin n)), gradient (fun y ↦ cutoffV c R t₁ j u y z.2) z.1⟫ ≤
      max (g z.1 z.2) 0 + (2 * (((2 * j : ℕ) : ℝ) + 2) *
        (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' + (j + 1)) / R ^ 2 *
        M ^ ((j : ℝ) / (j + 1)) * (max (u z.1 z.2) 0) ^ ((1 : ℝ) / (j + 1)) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hn⟩ 1, 0, fun h => ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) => v ⟨0, hn⟩) h
    simp at this
  obtain ⟨hzΓ, hvpos⟩ := hz
  obtain ⟨hy, ht, p, hp⟩ := mem_parabolicUpperContactSet.mp hzΓ
  rw [Set.mem_ofPred_eq] at hvpos
  set y := z.1
  set t := z.2
  have hR : 0 < R := pos_of_mem_ball hy
  set v := cutoffV c R t₁ j u with hv
  have hyt : z ∈ ball c R ×ˢ Ioc t₁ (t₁ + R ^ 2) := ⟨hy, ht⟩
  have hzC : z ∈ closedBall c R ×ˢ Icc t₁ (t₁ + R ^ 2) :=
    ⟨ball_subset_closedBall hy, Ioc_subset_Icc_self ht⟩
  set s := (t - t₁) / R ^ 2 with hs
  set ζ := 1 - ‖y - c‖ ^ 2 / R ^ 2 with hζ
  have hs0 : 0 < s := div_pos (by linarith [ht.1]) (by positivity)
  obtain ⟨hζ0, hζ1⟩ := one_sub_norm_sq_sub_div_mem_Ioc hy
  have hvy : v y t = (s * ζ ^ 2) ^ (j + 1) * u y t := cutoffV_eq j u y t
  have hu0 : 0 < u y t := by
    have hX : 0 < (s * ζ ^ 2) ^ (j + 1) := by positivity
    rw [hvy] at hvpos
    exact pos_of_mul_pos_right hvpos hX.le
  -- smoothness of slices
  have huz := hu z hzC
  have hsl : ContDiffAt ℝ 2 (fun x => u x t) y :=
    huz.comp y (contDiffAt_id.prodMk contDiffAt_const)
  have hslt : DifferentiableAt ℝ (u y) t :=
    (huz.comp t (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num)
  have hvsl : ContDiffAt ℝ 2 (fun x => v x t) y := by
    have h := (contDiffAt_cutoffV (c := c) (R := R) (t₁ := t₁) j huz).comp y
      ((contDiffAt_id (𝕜 := ℝ) (x := y)).prodMk (contDiffAt_const (c := t)))
    exact h
  -- the gradient bound from the contact plane
  set W : EuclideanSpace ℝ (Fin n) → ℝ :=
    (fun z ↦ (1 - ‖z - c‖ ^ 2 / R ^ 2) ^ (2 * j + 2)) * fun x => u x t with hW
  have hσ : 0 < s ^ (j + 1) := by positivity
  have hvW : ∀ x, v x t = s ^ (j + 1) * W x := fun x => by simp [hv, cutoffV, W, hs]
  have hWc : ∀ x ∈ closedBall c R, W x ≤ W y + ⟪(s ^ (j + 1))⁻¹ • p, x - y⟫ := by
    intro x hx
    have h := hp x hx t ⟨ht.1.le, le_rfl⟩
    rw [hvW, hvW] at h
    rw [inner_smul_left, RCLike.conj_to_real]
    have : W x ≤ W y + (s ^ (j + 1))⁻¹ * ⟪p, x - y⟫ := by
      rw [← mul_le_mul_iff_of_pos_left hσ]
      rw [mul_add, ← mul_assoc, mul_inv_cancel₀ hσ.ne', one_mul]
      exact h
    exact this
  have hWs : ∀ x ∈ sphere c R, W x = 0 := by
    intro x hx
    have : 1 - ‖x - c‖ ^ 2 / R ^ 2 = 0 := by
      rw [mem_sphere_iff_norm.mp hx, div_self (by positivity), sub_self]
    simp [W, this]
  have hWd : DifferentiableAt ℝ W y :=
    ((((contDiff_one_sub_norm_sq_sub_div c R).pow _).contDiffAt).mul hsl).differentiableAt
      (by norm_num)
  have hgrad := norm_fderiv_mul_le_of_contact hy hWd hWc hWs
  -- ellipticity at time `t`
  have hellt : UniformlyEllipticOn (ball c R) (fun x => a x t) lam
      (max lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)) := by
    refine uniformlyEllipticOn_of_bounds' hlam (fun x hx ξ => hell (x, t) ⟨hx, ht⟩ ξ)
      (fun x hx i k => (hbd (x, t) ⟨hx, ht⟩).1 i k)
  have hcut := parabolic_cutoff_le (a := a) (b := b) (cc := cc) (g := g) (u := u) (t₁ := t₁) j
    hellt (hbd z hyt).2.1 (hbd z hyt).2.2 hΛ' hy ht hsl hslt (hpde z hyt) hu0.le
    (by simpa [W] using hgrad)
  -- the symmetric part and the Hessian
  have hHs : (hessianMatrix (fun x => v x t) y).IsSymm := hessianMatrix_isSymm hvsl
  rw [sum_symmPart_mul_of_isSymm _ _ hHs]
  simp only [hessianMatrix_apply, inner_zero_left, sub_zero]
  refine hcut.trans ?_
  simp only [Fintype.card_fin] at hcut ⊢
  -- `s^j ζ^{2j} u = v^θ u^{1/(j+1)} ≤ M^θ (u⁺)^{1/(j+1)}`
  have hX : 0 ≤ s * ζ ^ 2 := by positivity
  have hkey : s ^ j * ζ ^ (2 * j) * u y t ≤
      M ^ ((j : ℝ) / (j + 1)) * (max (u y t) 0) ^ ((1 : ℝ) / (j + 1)) := by
    have e : s ^ j * ζ ^ (2 * j) * u y t = (s * ζ ^ 2) ^ j * u y t := by
      rw [mul_pow, ← pow_mul, mul_comm 2 j]
    rw [e, pow_mul_eq_rpow hX hu0.le, ← hvy, max_eq_left hu0.le]
    have hvM : v y t ≤ M := hM z hzC
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hvpos.le hvM (by positivity)) (Real.rpow_nonneg hu0.le _)
  have hA : 0 ≤ (2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' +
      (j + 1)) / R ^ 2 := by
    have : 0 ≤ Λ' := by
      have h1 := le_max_left lam (∑ _i : Fin n, ∑ _j : Fin n, Λ)
      have hβ : 0 ≤ β := (norm_nonneg _).trans (hbd z hyt).2.1
      have hγ : 0 ≤ γ₀ := (abs_nonneg _).trans (hbd z hyt).2.2
      nlinarith
    positivity
  have := mul_le_mul_of_nonneg_left hkey hA
  calc max (g y t) 0 + (2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' +
        (j + 1)) / R ^ 2 * s ^ j * ζ ^ (2 * j) * u y t
      = max (g y t) 0 + (2 * (((2 * j : ℕ) : ℝ) + 2) * (4 * ((2 * j : ℕ) : ℝ) + 12 + n) * Λ' +
        (j + 1)) / R ^ 2 * (s ^ j * ζ ^ (2 * j) * u y t) := by ring
    _ ≤ _ := by linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
