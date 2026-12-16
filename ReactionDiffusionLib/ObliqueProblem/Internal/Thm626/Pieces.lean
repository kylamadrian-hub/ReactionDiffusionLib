/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Interior

/-!
# The local estimates at scale `r`

The unit-scale estimates `exists_flat_oblique_estimate_rhs` and `exists_interior_estimate` are
transported by `x ↦ p + r x` to the half-ball `B_r(p) ∩ {xₙ > pₙ}`. With the weighted bounds
`|u| ≤ M₀`, `|φ| ≤ M_φ`, `r ‖Dφ‖ ≤ M_φ`, `r^{1+α} [Dφ]_α ≤ M_φ`, `|f| ≤ M_f`, `r^α [f]_α ≤ M_f`,
and `Λ = M₀ + r M_φ + r² M_f`:

* `exists_boundary_piece` (`pₙ = 0`, oblique condition on the flat part): on `B_{r/8}(p)⁺`,
  `r ‖Du‖, r² ‖D²u‖ ≤ C Λ` and `r^{2+α} ‖D²u(x) - D²u(y)‖ ≤ C Λ |x - y|^α`;
* `exists_interior_piece` (no boundary condition): the same bounds on `B_{r/4}(p + r eₙ / 2)`,
  with `Λ = M₀ + r² M_f`.

Under the scaling the coefficient `a` becomes `r a ≤ 0`, so the constants do not depend on `a`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm626

open Set Metric InnerProductSpace
open scoped NNReal Laplacian

variable {m : ℕ}

/-- The affine map sends the unit half-ball into `B_r(p) ∩ {xₙ > pₙ}`. -/
theorem affine_mem_halfBall {p y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}) :
    p + r • y ∈ ball p r ∩ {x | p (Fin.last m) < x (Fin.last m)} := by
  refine ⟨(mem_ball_affine_iff p hr y).2 hy.1, ?_⟩
  have h : 0 < y (Fin.last m) := hy.2
  change p (Fin.last m) < (p + r • y) (Fin.last m)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

theorem affine_mem_halfBall_le {p y : EuclideanSpace ℝ (Fin (m + 1))} {r : ℝ} (hr : 0 < r)
    (hy : y ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) :
    p + r • y ∈ ball p r ∩ {x | p (Fin.last m) ≤ x (Fin.last m)} := by
  refine ⟨(mem_ball_affine_iff p hr y).2 hy.1, ?_⟩
  have h : 0 ≤ y (Fin.last m) := hy.2
  change p (Fin.last m) ≤ (p + r • y) (Fin.last m)
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  nlinarith

/-- A point of `B_{rρ}(p + r c)` is `p + r y` with `y ∈ B_ρ(c)`; the sign of `yₙ` is that of
`xₙ - pₙ`. -/
theorem exists_affine_preimage {p c x : EuclideanSpace ℝ (Fin (m + 1))} {r ρ : ℝ} (hr : 0 < r)
    (hx : x ∈ ball (p + r • c) (r * ρ)) :
    ∃ y ∈ ball c ρ, p + r • y = x ∧
      (p (Fin.last m) < x (Fin.last m) → 0 < y (Fin.last m)) := by
  refine ⟨r⁻¹ • (x - p), ?_, affine_inv p hr.ne' x, fun h ↦ ?_⟩
  · rw [← mem_ball_affine_iff' p c hr, affine_inv p hr.ne' x]; exact hx
  · simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hr) (by linarith)

/-- The Laplacian (as a sum of coordinate second derivatives) under `y ↦ p + r y`. -/
theorem laplacian_comp_affine (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : r ≠ 0) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ (fun y ↦ u (p + r • y)) y = r ^ 2 * ∑ i, iteratedFDeriv ℝ 2 u (p + r • y)
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [laplacian_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedFDeriv_comp_affine u p hr, smul_apply, smul_eq_mul]

theorem norm_iteratedFDeriv_two_comp_affine (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ u (p + r • y)) y‖ =
      r ^ 2 * ‖iteratedFDeriv ℝ 2 u (p + r • y)‖ := by
  rw [iteratedFDeriv_comp_affine u p hr.ne', norm_smul, Real.norm_eq_abs,
    abs_of_pos (pow_pos hr 2)]

theorem norm_iteratedFDeriv_two_sub_comp_affine (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r)
    (y z : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖iteratedFDeriv ℝ 2 (fun y ↦ u (p + r • y)) y - iteratedFDeriv ℝ 2 (fun y ↦ u (p + r • y)) z‖ =
      r ^ 2 * ‖iteratedFDeriv ℝ 2 u (p + r • y) - iteratedFDeriv ℝ 2 u (p + r • z)‖ := by
  rw [iteratedFDeriv_comp_affine u p hr.ne', iteratedFDeriv_comp_affine u p hr.ne', ← smul_sub,
    norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hr 2)]

theorem norm_fderiv_comp_affine (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (p : EuclideanSpace ℝ (Fin (m + 1))) {r : ℝ} (hr : 0 < r) (y : EuclideanSpace ℝ (Fin (m + 1))) :
    ‖fderiv ℝ (fun y ↦ u (p + r • y)) y‖ = r * ‖fderiv ℝ u (p + r • y)‖ := by
  rw [fderiv_comp_affine u p hr.ne', norm_smul, Real.norm_eq_abs, abs_of_pos hr]

/-- Rescaling a Hölder bound: `r² N ≤ K (d / r)^α` gives `r^{2+α} N ≤ K d^α`. -/
theorem rpow_two_add_mul_le {r N K d : ℝ} {α : ℝ} (hr : 0 < r) (hd : 0 ≤ d)
    (h : r ^ 2 * N ≤ K * (d / r) ^ α) : r ^ (2 + α) * N ≤ K * d ^ α := by
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  rw [Real.rpow_add hr, Real.div_rpow hd hr.le] at *
  rw [show r ^ (2 : ℝ) = r ^ 2 by exact_mod_cast Real.rpow_natCast r 2]
  have h2 := mul_le_mul_of_nonneg_left h hrα.le
  calc r ^ 2 * r ^ α * N = r ^ α * (r ^ 2 * N) := by ring
    _ ≤ r ^ α * (K * (d ^ α / r ^ α)) := h2
    _ = K * d ^ α := by field_simp

/-- Rescaling the Hölder bound of `f`: `r^α [f]_α ≤ M` on `B_r(p)⁺` gives `[r² f(p + r·)]_α ≤ r² M`
on the unit half-ball. -/
theorem holder_comp_affine {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {p : EuclideanSpace ℝ (Fin (m + 1))} {r M : ℝ} {α : ℝ} (hr : 0 < r)
    {x y : EuclideanSpace ℝ (Fin (m + 1))}
    (h : r ^ α * |g (p + r • x) - g (p + r • y)| ≤ M * dist (p + r • x) (p + r • y) ^ α) :
    |r ^ 2 * g (p + r • x) - r ^ 2 * g (p + r • y)| ≤ r ^ 2 * M * dist x y ^ α := by
  rw [dist_affine p hr.le, Real.mul_rpow hr.le dist_nonneg] at h
  have hrα : 0 < r ^ α := Real.rpow_pos_of_pos hr α
  have h1 : |g (p + r • x) - g (p + r • y)| ≤ M * dist x y ^ α := by
    have : r ^ α * |g (p + r • x) - g (p + r • y)| ≤ r ^ α * (M * dist x y ^ α) := by
      linarith
    exact le_of_mul_le_mul_left this hrα
  rw [← mul_sub, abs_mul, abs_of_pos (pow_pos hr 2), mul_assoc]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The boundary piece** (`pₙ = 0`): the estimate on `B_{r/8}(p)⁺`, uniform in `a ≤ 0`. -/
theorem exists_boundary_piece (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {p b : EuclideanSpace ℝ (Fin (m + 1))} {r a M₀ Mφ Mf : ℝ}
      {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {φ : EuclideanSpace ℝ (Fin m) → ℝ}
      {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ},
      p (Fin.last m) = 0 → 0 < r → a ≤ 0 → ‖b‖ = 1 → κ ≤ b (Fin.last m) →
      0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
      ContDiffOn ℝ 2 u (ball p r ∩ {x | 0 < x (Fin.last m)}) →
      ContinuousOn u (ball p r ∩ {x | 0 ≤ x (Fin.last m)}) →
      ContinuousOn Du (ball p r ∩ {x | 0 ≤ x (Fin.last m)}) →
      EqOn Du (fderiv ℝ u) (ball p r ∩ {x | 0 < x (Fin.last m)}) →
      (∀ x ∈ ball p r ∩ {x | 0 < x (Fin.last m)}, ∑ i, iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
      (∀ x ∈ ball p r ∩ {x | 0 < x (Fin.last m)}, |u x| ≤ M₀) →
      (∀ x ∈ ball p r ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ Mf) →
      (∀ x ∈ ball p r ∩ {x | 0 < x (Fin.last m)}, ∀ y ∈ ball p r ∩ {x | 0 < x (Fin.last m)},
        r ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
      ContDiffOn ℝ 1 φ (flatEmb m ⁻¹' ball p r) →
      (∀ x' ∈ flatEmb m ⁻¹' ball p r, |φ x'| ≤ Mφ) →
      (∀ x' ∈ flatEmb m ⁻¹' ball p r, r * ‖fderiv ℝ φ x'‖ ≤ Mφ) →
      (∀ x' ∈ flatEmb m ⁻¹' ball p r, ∀ y' ∈ flatEmb m ⁻¹' ball p r,
        r ^ (1 + (α : ℝ)) * ‖fderiv ℝ φ x' - fderiv ℝ φ y'‖ ≤ Mφ * dist x' y' ^ (α : ℝ)) →
      (∀ x' ∈ flatEmb m ⁻¹' ball p r, a * u (flatEmb m x') + Du (flatEmb m x') b = φ x') →
      ∀ x ∈ ball p (r / 8), 0 < x (Fin.last m) →
        r * ‖fderiv ℝ u x‖ ≤ C * (M₀ + r * Mφ + r ^ 2 * Mf) ∧
        r ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + r * Mφ + r ^ 2 * Mf) ∧
        ∀ y ∈ ball p (r / 8), 0 < y (Fin.last m) →
          r ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + r * Mφ + r ^ 2 * Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨C, hC, hB⟩ := exists_flat_oblique_estimate_rhs m hα0 hα1 hκ
  refine ⟨C, hC, ?_⟩
  intro p b r a M₀ Mφ Mf u f φ Du hp hr ha hb hκb hM₀ hMφ hMf hu hucont hDucont hDu hΔ hu0 hf0
    hfα hφ hφ0 hφ1 hφα hbc
  have hA : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {x | 0 < x (Fin.last m)},
      p + r • y ∈ ball p r ∩ {x | 0 < x (Fin.last m)} := fun y hy ↦ by
    have h := affine_mem_halfBall (p := p) hr hy
    rwa [hp] at h
  have hĀ : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {x | 0 ≤ x (Fin.last m)},
      p + r • y ∈ ball p r ∩ {x | 0 ≤ x (Fin.last m)} := fun y hy ↦ by
    have h := affine_mem_halfBall_le (p := p) hr hy
    rwa [hp] at h
  set p' := flatProj m p with hp'
  have hιA : ∀ x', flatEmb m (p' + r • x') = p + r • flatEmb m x' := fun x' ↦ by
    rw [flatEmb_add_smul, hp', flatEmb_flatProj hp]
  have hT : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      p' + r • x' ∈ flatEmb m ⁻¹' ball p r := fun x' hx' ↦ by
    change flatEmb m (p' + r • x') ∈ ball p r
    rw [hιA, mem_ball_affine_iff p hr, mem_ball_zero_iff, norm_flatEmb]
    exact mem_ball_zero_iff.1 hx'
  have hTo : IsOpen (flatEmb m ⁻¹' ball p r) := isOpen_ball.preimage (flatEmb m).continuous
  have hφd : ∀ z ∈ flatEmb m ⁻¹' ball p r, DifferentiableAt ℝ φ z := fun z hz ↦
    (hφ.contDiffAt (hTo.mem_nhds hz)).differentiableAt one_ne_zero
  have hfdφ : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      fderiv ℝ (fun x' ↦ r • φ (p' + r • x')) x' = (r * r) • fderiv ℝ φ (p' + r • x') := by
    intro x' hx'
    have h := fderiv_comp_affine (fun z ↦ r • φ z) p' hr.ne' x'
    rw [h, show (fun z ↦ r • φ z) = r • φ from rfl, fderiv_const_smul (hφd _ (hT x' hx')) r,
      smul_smul]
  have hconc := hB (u := fun y ↦ u (p + r • y)) (f := fun y ↦ r ^ 2 * f (p + r • y))
    (φ := fun x' ↦ r • φ (p' + r • x')) (Du := fun y ↦ r • Du (p + r • y)) (a := r * a)
    (M₀ := M₀) (Mφ := r * Mφ) (Mf := r ^ 2 * Mf) (b := b)
    (by nlinarith) hb hκb hM₀ (by positivity) (by positivity)
    ((contDiffOn_comp_affine hu p r).mono fun y hy ↦ hA y hy)
    ((continuousOn_comp_affine hucont p r).mono fun y hy ↦ hĀ y hy)
    (((continuousOn_comp_affine hDucont p r).mono fun y hy ↦ hĀ y hy).const_smul r)
    (fun y hy ↦ by beta_reduce; rw [fderiv_comp_affine u p hr.ne', hDu (hA y hy)])
    (fun y hy ↦ by rw [laplacian_comp_affine u p hr.ne', hΔ _ (hA y hy)])
    (fun y hy ↦ hu0 _ (hA y hy))
    (fun y hy ↦ by
      rw [abs_mul, abs_of_pos (pow_pos hr 2)]
      exact mul_le_mul_of_nonneg_left (hf0 _ (hA y hy)) (by positivity))
    (fun x hx y hy ↦ holder_comp_affine hr (hfα _ (hA x hx) _ (hA y hy)))
    (((contDiffOn_comp_affine hφ p' r).mono fun x' hx' ↦ hT x' hx').const_smul r)
    (fun x' hx' ↦ by
      rw [smul_eq_mul, abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left (hφ0 _ (hT x' hx')) hr.le)
    (fun x' hx' ↦ by
      rw [hfdφ x' hx', norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hr hr), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hφ1 _ (hT x' hx')) hr.le)
    (fun x' hx' y' hy' ↦ by
      rw [hfdφ x' hx', hfdφ y' hy', ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hr hr)]
      have h := hφα _ (hT x' hx') _ (hT y' hy')
      rw [dist_affine p' hr.le, Real.mul_rpow hr.le dist_nonneg, Real.rpow_add hr,
        Real.rpow_one] at h
      have hrα : 0 < r ^ (α : ℝ) := Real.rpow_pos_of_pos hr _
      have h1 : r * ‖fderiv ℝ φ (p' + r • x') - fderiv ℝ φ (p' + r • y')‖ ≤
          Mφ * dist x' y' ^ (α : ℝ) := by
        refine le_of_mul_le_mul_left ?_ hrα
        nlinarith
      calc r * r * ‖fderiv ℝ φ (p' + r • x') - fderiv ℝ φ (p' + r • y')‖
          = r * (r * ‖fderiv ℝ φ (p' + r • x') - fderiv ℝ φ (p' + r • y')‖) := by ring
        _ ≤ r * (Mφ * dist x' y' ^ (α : ℝ)) := mul_le_mul_of_nonneg_left h1 hr.le
        _ = r * Mφ * dist x' y' ^ (α : ℝ) := by ring)
    (fun x' hx' ↦ by
      have h := hbc _ (hT x' hx')
      rw [hιA] at h
      simp only [smul_apply, smul_eq_mul]
      rw [← h]; ring)
  intro x hx hxn
  have hx' : x ∈ ball (p + r • (0 : EuclideanSpace ℝ (Fin (m + 1)))) (r * (1 / 8)) := by
    rwa [smul_zero, add_zero, show r * (1 / 8) = r / 8 by ring]
  obtain ⟨y, hy, rfl, hyn⟩ := exists_affine_preimage hr hx'
  obtain ⟨h1, h2, h3⟩ := hconc y hy (hyn (by rw [hp]; exact hxn))
  refine ⟨by rwa [norm_fderiv_comp_affine u p hr] at h1,
    by rwa [norm_iteratedFDeriv_two_comp_affine u p hr] at h2, fun z hz hzn ↦ ?_⟩
  have hz' : z ∈ ball (p + r • (0 : EuclideanSpace ℝ (Fin (m + 1)))) (r * (1 / 8)) := by
    rwa [smul_zero, add_zero, show r * (1 / 8) = r / 8 by ring]
  obtain ⟨y', hy', rfl, hyn'⟩ := exists_affine_preimage hr hz'
  have h4 := h3 y' hy' (hyn' (by rw [hp]; exact hzn))
  rw [norm_iteratedFDeriv_two_sub_comp_affine u p hr] at h4
  refine rpow_two_add_mul_le hr dist_nonneg ?_
  rwa [dist_affine p hr.le, mul_div_cancel_left₀ _ hr.ne']

/-- **The interior piece**: the estimate on `B_{r/4}(q + r eₙ / 2)`. -/
theorem exists_interior_piece (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {q : EuclideanSpace ℝ (Fin (m + 1))} {r M₀ Mf : ℝ}
      {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
      0 < r → 0 ≤ M₀ → 0 ≤ Mf →
      ContDiffOn ℝ 2 u (ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)}) →
      (∀ x ∈ ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)}, ∑ i, iteratedFDeriv ℝ 2 u x
        ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] = f x) →
      (∀ x ∈ ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)}, |u x| ≤ M₀) →
      (∀ x ∈ ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)}, |f x| ≤ Mf) →
      (∀ x ∈ ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)},
        ∀ y ∈ ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)},
          r ^ (α : ℝ) * |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
      ∀ x ∈ ball (q + r • interiorCentre m) (r / 4),
        r * ‖fderiv ℝ u x‖ ≤ C * (M₀ + r ^ 2 * Mf) ∧
        r ^ 2 * ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + r ^ 2 * Mf) ∧
        ∀ y ∈ ball (q + r • interiorCentre m) (r / 4),
          r ^ (2 + (α : ℝ)) * ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + r ^ 2 * Mf) * dist x y ^ (α : ℝ) := by
  obtain ⟨C, hC, hI⟩ := exists_interior_estimate m hα0 hα1
  refine ⟨C, hC, ?_⟩
  intro q r M₀ Mf u f hr hM₀ hMf hu hΔ hu0 hf0 hfα
  have hA : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 ∩ {x | 0 < x (Fin.last m)},
      q + r • y ∈ ball q r ∩ {x | q (Fin.last m) < x (Fin.last m)} := fun y hy ↦
    affine_mem_halfBall hr hy
  have hconc := hI (u := fun y ↦ u (q + r • y)) (f := fun y ↦ r ^ 2 * f (q + r • y))
    (M₀ := M₀) (Mf := r ^ 2 * Mf) hM₀ (by positivity)
    ((contDiffOn_comp_affine hu q r).mono fun y hy ↦ hA y hy)
    (fun y hy ↦ by rw [laplacian_comp_affine u q hr.ne', hΔ _ (hA y hy)])
    (fun y hy ↦ hu0 _ (hA y hy))
    (fun y hy ↦ by
      rw [abs_mul, abs_of_pos (pow_pos hr 2)]
      exact mul_le_mul_of_nonneg_left (hf0 _ (hA y hy)) (by positivity))
    (fun x hx y hy ↦ holder_comp_affine hr (hfα _ (hA x hx) _ (hA y hy)))
  intro x hx
  have hx' : x ∈ ball (q + r • interiorCentre m) (r * (1 / 4)) := by
    rwa [show r * (1 / 4) = r / 4 by ring]
  obtain ⟨y, hy, rfl, -⟩ := exists_affine_preimage hr hx'
  obtain ⟨h1, h2, h3⟩ := hconc y hy
  refine ⟨by rwa [norm_fderiv_comp_affine u q hr] at h1,
    by rwa [norm_iteratedFDeriv_two_comp_affine u q hr] at h2, fun z hz ↦ ?_⟩
  have hz' : z ∈ ball (q + r • interiorCentre m) (r * (1 / 4)) := by
    rwa [show r * (1 / 4) = r / 4 by ring]
  obtain ⟨y', hy', rfl, -⟩ := exists_affine_preimage hr hz'
  have h4 := h3 y' hy'
  rw [norm_iteratedFDeriv_two_sub_comp_affine u q hr] at h4
  refine rpow_two_add_mul_le hr dist_nonneg ?_
  rwa [dist_affine q hr.le, mul_div_cancel_left₀ _ hr.ne']

end ReactionDiffusionLib.ObliqueProblem.Thm626
