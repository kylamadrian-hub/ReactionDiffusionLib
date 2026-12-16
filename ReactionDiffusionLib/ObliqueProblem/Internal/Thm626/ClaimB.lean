/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import ReactionDiffusionLib.ObliqueProblem.Internal.Thm626.Scaling
import ReactionDiffusionLib.ObliqueProblem.Internal.DirichletRemoval.Traces
import ReactionDiffusionLib.ObliqueProblem.Internal.FlatHarmonicEstimate.Estimate
import TauCeti.Topology.MetricSpace.Holder

/-!
# The flat oblique estimate with a right-hand side (unit half-ball)

Let `n = m + 1`, `B₁⁺ = B₁(0) ∩ {xₙ > 0}` and `T₁ = {(x', 0) : |x'| < 1}`. Let `u ∈ C²(B₁⁺)`
be continuous on `B₁⁺ ∪ T₁`, with `Du` extending continuously to `B₁⁺ ∪ T₁`, `Δu = f` in `B₁⁺`
and `a u + b · Du = φ` on `T₁`, where `a ≤ 0`, `|b| = 1`, `bₙ ≥ κ > 0`. If `|u| ≤ M₀`,
`|f| ≤ M_f`, `[f]_α ≤ M_f`, `|φ|, ‖Dφ‖, [Dφ]_α ≤ M_φ`, then on `B⁺_{1/8}`
`‖Du‖, ‖D²u‖ ≤ C Λ` and `‖D²u(x) - D²u(y)‖ ≤ C Λ |x - y|^α`, where `Λ = M₀ + M_φ + M_f` and
`C = C(n, α, κ)` does not depend on `a` (`exists_flat_oblique_estimate_rhs`).

The proof subtracts the function `w` of `exists_dirichletRemoval_withTraces` (`Δw = f`, `w = 0` on
`T₁`), so that `z = u - w` is harmonic and satisfies `a z + b · Dz = φ - b · Dw` on `T₁`; then
`exists_flat_oblique_estimate` applies to `z`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.ObliqueProblem.Thm626

open Set Metric InnerProductSpace
open scoped NNReal Laplacian

variable {m : ℕ}

/-- The Laplacian as the sum of the pure second derivatives along the coordinate axes. -/
theorem laplacian_eq_sum (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (x : EuclideanSpace ℝ (Fin (m + 1))) :
    Δ u x = ∑ i, iteratedFDeriv ℝ 2 u x
      ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u (EuclideanSpace.basisFun _ ℝ)]
  simp [EuclideanSpace.basisFun_apply]

/-- The difference of two `C²` solutions of `Δ v = f` on an open set is harmonic there. -/
theorem harmonicOnNhd_sub_of_laplacian_eq {U : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    (hU : IsOpen U) {u w f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 2 u U) (hw : ContDiffOn ℝ 2 w U)
    (hΔu : ∀ x ∈ U, Δ u x = f x) (hΔw : ∀ x ∈ U, Δ w x = f x) :
    HarmonicOnNhd (u - w) U := fun x hx ↦ by
  refine ⟨(hu.contDiffAt (hU.mem_nhds hx)).sub (hw.contDiffAt (hU.mem_nhds hx)), ?_⟩
  filter_upwards [hU.mem_nhds hx] with y hy
  rw [ContDiffAt.laplacian_sub (hu.contDiffAt (hU.mem_nhds hy)) (hw.contDiffAt (hU.mem_nhds hy)),
    hΔu y hy, hΔw y hy, sub_self, Pi.zero_apply]

theorem continuous_lastCoord :
    Continuous fun y : EuclideanSpace ℝ (Fin (m + 1)) ↦ y (Fin.last m) :=
  (EuclideanSpace.proj (Fin.last m) : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ).continuous

theorem isOpen_ball_inter_lt (c : EuclideanSpace ℝ (Fin (m + 1))) (r t : ℝ) :
    IsOpen (ball c r ∩ {x : EuclideanSpace ℝ (Fin (m + 1)) | t < x (Fin.last m)}) :=
  isOpen_ball.inter (isOpen_lt continuous_const continuous_lastCoord)

/-- The `x' ↦ (b · Dw)(x', 0)` term: its derivative and `C^{1,α}` bounds, from the traces of
`Dw` and `D²w` on the flat part. -/
private theorem trace_term
    {G₁ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {L : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {b : EuclideanSpace ℝ (Fin (m + 1))} (hb : ‖b‖ = 1) {α : ℝ≥0} (hα : 0 < α) {N : ℝ}
    (hN : 0 ≤ N)
    (hG₁ : ∀ x ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)},
      HasFDerivWithinAt G₁ (L x) (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) x)
    (hL : ∀ x ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}, ‖L x‖ ≤ N)
    (hLH : HolderOnWith N.toNNReal α L (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)})) :
    let g : EuclideanSpace ℝ (Fin m) → ℝ := fun x' ↦ G₁ (flatEmb m x') b
    ContDiffOn ℝ 1 g (ball 0 1) ∧
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, DifferentiableAt ℝ g x') ∧
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖fderiv ℝ g x'‖ ≤ N) ∧
      ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖fderiv ℝ g x' - fderiv ℝ g y'‖ ≤ N * dist x' y' ^ (α : ℝ) := by
  intro g
  have hmem : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      flatEmb m x' ∈ ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)} := fun x' hx' ↦
    ⟨by rw [mem_ball_zero_iff, norm_flatEmb]; exact mem_ball_zero_iff.1 hx', by simp⟩
  set Dg : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    fun x' ↦ (ContinuousLinearMap.apply ℝ ℝ b).comp ((L (flatEmb m x')).comp (flatEmb m))
  have hDg : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, HasFDerivAt g (Dg x') x' := by
    intro x' hx'
    have h1 : HasFDerivWithinAt (G₁ ∘ flatEmb m) ((L (flatEmb m x')).comp (flatEmb m))
        (ball 0 1) x' :=
      (hG₁ _ (hmem x' hx')).comp x' (flatEmb m).hasFDerivWithinAt fun y' hy' ↦ hmem y' hy'
    exact (ContinuousLinearMap.apply ℝ ℝ b).hasFDerivAt.comp x'
      (h1.hasFDerivAt (isOpen_ball.mem_nhds hx'))
  have hfd : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, fderiv ℝ g x' = Dg x' :=
    fun x' hx' ↦ (hDg x' hx').fderiv
  have hDgapp : ∀ x' v, Dg x' v = L (flatEmb m x') (flatEmb m v) b := fun _ _ ↦ rfl
  have hnorm : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖Dg x'‖ ≤ N := by
    intro x' hx'
    refine ContinuousLinearMap.opNorm_le_bound _ hN fun v ↦ ?_
    rw [hDgapp]
    refine ((L (flatEmb m x')).le_opNorm₂ _ _).trans ?_
    rw [hb, mul_one, norm_flatEmb]
    exact mul_le_mul_of_nonneg_right (hL _ (hmem x' hx')) (norm_nonneg _)
  have hhol : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖Dg x' - Dg y'‖ ≤ N * dist x' y' ^ (α : ℝ) := by
    intro x' hx' y' hy'
    have hd := hLH.dist_le (hmem x' hx') (hmem y' hy')
    rw [dist_eq_norm, dist_flatEmb, Real.coe_toNNReal _ hN] at hd
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have e : (Dg x' - Dg y') v = (L (flatEmb m x') - L (flatEmb m y')) (flatEmb m v) b := by
      simp [Dg]
    rw [e]
    refine ((L (flatEmb m x') - L (flatEmb m y')).le_opNorm₂ _ _).trans ?_
    rw [hb, mul_one, norm_flatEmb]
    exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
  have hcont : ContinuousOn Dg (ball 0 1) :=
    (HolderOnWith.of_dist_le (C := N.toNNReal) (r := α) fun x' hx' y' hy' ↦ by
      rw [dist_eq_norm, Real.coe_toNNReal _ hN]; exact hhol x' hx' y' hy').continuousOn hα
  refine ⟨?_, fun x' hx' ↦ (hDg x' hx').differentiableAt, fun x' hx' ↦ by
    rw [hfd x' hx']; exact hnorm x' hx', fun x' hx' y' hy' ↦ by
    rw [hfd x' hx', hfd y' hy']; exact hhol x' hx' y' hy'⟩
  rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
  refine ⟨fun x' hx' ↦ (hDg x' hx').differentiableAt.differentiableWithinAt,
    fun h ↦ by simp at h, ?_⟩
  rw [contDiffOn_zero]
  exact hcont.congr fun x' hx' ↦ hfd x' hx'

/-- **The flat oblique estimate with a right-hand side, uniform in `a`** (unit half-ball,
operator norms). -/
theorem exists_flat_oblique_estimate_rhs (m : ℕ) {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1) {κ : ℝ}
    (hκ : 0 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
      {φ : EuclideanSpace ℝ (Fin m) → ℝ}
      {Du : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
      {a M₀ Mφ Mf : ℝ} {b : EuclideanSpace ℝ (Fin (m + 1))},
      a ≤ 0 → ‖b‖ = 1 → κ ≤ b (Fin.last m) → 0 ≤ M₀ → 0 ≤ Mφ → 0 ≤ Mf →
      ContDiffOn ℝ 2 u (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) →
      ContinuousOn u (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) →
      ContinuousOn Du (ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}) →
      EqOn Du (fderiv ℝ u) (ball 0 1 ∩ {x | 0 < x (Fin.last m)}) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, Δ u x = f x) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |u x| ≤ M₀) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, |f x| ≤ Mf) →
      (∀ x ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)}, ∀ y ∈ ball 0 1 ∩ {x | 0 < x (Fin.last m)},
        |f x - f y| ≤ Mf * dist x y ^ (α : ℝ)) →
      ContDiffOn ℝ 1 φ (ball 0 1) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, |φ x'| ≤ Mφ) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖fderiv ℝ φ x'‖ ≤ Mφ) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖fderiv ℝ φ x' - fderiv ℝ φ y'‖ ≤ Mφ * dist x' y' ^ (α : ℝ)) →
      (∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        a * u (flatEmb m x') + Du (flatEmb m x') b = φ x') →
      ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
        ‖fderiv ℝ u x‖ ≤ C * (M₀ + Mφ + Mf) ∧ ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (M₀ + Mφ + Mf) ∧
        ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < y (Fin.last m) →
          ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 u y‖ ≤
            C * (M₀ + Mφ + Mf) * dist x y ^ (α : ℝ) := by
  have hα0' : (0 : ℝ) < α := NNReal.coe_pos.2 hα0
  have hα1' : (α : ℝ) < 1 := by exact_mod_cast hα1
  obtain ⟨CA, hCA, hA⟩ := exists_flat_oblique_estimate m hα0' hα1' hκ
  obtain ⟨CW, hCW', hW⟩ := exists_dirichletRemoval_withTraces hα0 hα1 m
  have hCW : 0 ≤ CW := hCW'.le
  refine ⟨2 * CA * (1 + CW) + CW, by positivity, ?_⟩
  intro u f φ Du a M₀ Mφ Mf b ha hb hκb hM₀ hMφ hMf hu hucont hDucont hDu hΔ hu0 hf0 hfα hφ
    hφ0 hφ1 hφα hbc
  set U : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1 ∩ {x | 0 < x (Fin.last m)} with hU_def
  set Ū : Set (EuclideanSpace ℝ (Fin (m + 1))) := ball 0 1 ∩ {x | 0 ≤ x (Fin.last m)}
    with hŪ_def
  have hUo : IsOpen U := isOpen_ball_inter_lt 0 1 0
  have hfH : HolderOnWith Mf.toNNReal α f U := HolderOnWith.of_dist_le fun x hx y hy ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal _ hMf]; exact hfα x hx y hy
  obtain ⟨w, G₁, G₂, L, hwc, hwcd, hwΔ, hw0, hwb, hwH, hG₁c, hG₁e, -, -, hŪb, -, hLH, -, -, -,
    hG₁F⟩ := hW hMf hf0 hfH
  have hCWM : 0 ≤ CW * Mf := mul_nonneg hCW hMf
  -- The data of `z = u - w`.
  obtain ⟨hgC, hgD, hg1, hgα⟩ := trace_term (b := b) hb hα0 hCWM hG₁F
    (fun x hx ↦ (hŪb x hx).2.2.2) hLH
  set g : EuclideanSpace ℝ (Fin m) → ℝ := fun x' ↦ G₁ (flatEmb m x') b with hg_def
  set ψ : EuclideanSpace ℝ (Fin m) → ℝ := fun x' ↦ φ x' - g x' with hψ_def
  have hmem : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, flatEmb m x' ∈ Ū := fun x' hx' ↦
    ⟨by rw [mem_ball_zero_iff, norm_flatEmb]; exact mem_ball_zero_iff.1 hx', by simp⟩
  have hψfd : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      fderiv ℝ ψ x' = fderiv ℝ φ x' - fderiv ℝ g x' := fun x' hx' ↦
    fderiv_sub ((hφ.contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt one_ne_zero)
      (hgD x' hx')
  have hK : 0 ≤ Mφ + CW * Mf := by positivity
  have hψ0 : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, |ψ x'| ≤ Mφ + CW * Mf := by
    intro x' hx'
    have h1 : |g x'| ≤ CW * Mf := by
      have := (G₁ (flatEmb m x')).le_opNorm b
      rw [hb, mul_one, ← Real.norm_eq_abs] at *
      exact this.trans (hŪb _ (hmem x' hx')).2.1
    calc |ψ x'| ≤ |φ x'| + |g x'| := abs_sub _ _
      _ ≤ _ := add_le_add (hφ0 x' hx') h1
  have hψ1 : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1, ‖fderiv ℝ ψ x'‖ ≤ Mφ + CW * Mf := by
    intro x' hx'
    rw [hψfd x' hx']
    exact (norm_sub_le _ _).trans (add_le_add (hφ1 x' hx') (hg1 x' hx'))
  have hψα : ∀ x' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
      ∀ y' ∈ ball (0 : EuclideanSpace ℝ (Fin m)) 1,
        ‖fderiv ℝ ψ x' - fderiv ℝ ψ y'‖ ≤ (Mφ + CW * Mf) * ‖x' - y'‖ ^ (α : ℝ) := by
    intro x' hx' y' hy'
    rw [hψfd x' hx', hψfd y' hy', ← dist_eq_norm x' y']
    have e : fderiv ℝ φ x' - fderiv ℝ g x' - (fderiv ℝ φ y' - fderiv ℝ g y') =
        (fderiv ℝ φ x' - fderiv ℝ φ y') - (fderiv ℝ g x' - fderiv ℝ g y') := by abel
    rw [e, add_mul]
    exact (norm_sub_le _ _).trans (add_le_add (hφα x' hx' y' hy') (hgα x' hx' y' hy'))
  -- Claim A for `z = u - w`.
  have hzh : HarmonicOnNhd (u - w) U :=
    harmonicOnNhd_sub_of_laplacian_eq hUo hu hwcd hΔ hwΔ
  have hdu : ∀ x ∈ U, DifferentiableAt ℝ u x := fun x hx ↦
    (hu.contDiffAt (hUo.mem_nhds hx)).differentiableAt two_ne_zero
  have hdw : ∀ x ∈ U, DifferentiableAt ℝ w x := fun x hx ↦
    (hwcd.contDiffAt (hUo.mem_nhds hx)).differentiableAt two_ne_zero
  have hŪsub : Ū ⊆ closedBall 0 1 ∩ {x | 0 ≤ x (Fin.last m)} :=
    inter_subset_inter_left _ ball_subset_closedBall
  obtain ⟨hA1, hA2⟩ := hA (z := u - w) (G := Du - G₁) (ψ := ψ) (a := a)
    (M := M₀ + CW * Mf) (K := Mφ + CW * Mf) ha hb hκb
    (hucont.sub (hwc.mono hŪsub))
    (fun x hx hxn ↦ by
      rw [Pi.sub_apply]
      exact (abs_sub _ _).trans (add_le_add (hu0 x ⟨hx, hxn⟩) (hwb x ⟨hx, hxn⟩).1))
    (fun x hx hxn ↦ by
      have h1 := (hdu x ⟨hx, hxn⟩).hasFDerivAt
      have h2 := (hdw x ⟨hx, hxn⟩).hasFDerivAt
      rw [← hDu ⟨hx, hxn⟩] at h1
      rw [← hG₁e ⟨hx, hxn⟩] at h2
      exact h1.sub h2)
    (hDucont.sub hG₁c) hzh (hφ.sub hgC) hψ0 hψ1 hψα
    (fun x' hx' ↦ by
      have h0 : w (flatEmb m x') = 0 := hw0 _ (hŪsub (hmem x' hx')).1 (flatEmb_last x')
      have h1 := hbc x' hx'
      rw [← flatEmb_apply]
      simp only [Pi.sub_apply, sub_apply, hψ_def, hg_def, h0]
      rw [← h1]; ring)
  -- Back to `u = z + w`.
  have hΛ : 0 ≤ M₀ + Mφ + Mf := by positivity
  have hMK : M₀ + CW * Mf + (Mφ + CW * Mf) ≤ 2 * (1 + CW) * (M₀ + Mφ + Mf) := by
    nlinarith [mul_nonneg hCW hM₀, mul_nonneg hCW hMφ]
  have hAK : CA * (M₀ + CW * Mf + (Mφ + CW * Mf)) ≤ 2 * CA * (1 + CW) * (M₀ + Mφ + Mf) := by
    have := mul_le_mul_of_nonneg_left hMK hCA
    linarith
  have hWK : CW * Mf ≤ CW * (M₀ + Mφ + Mf) := mul_le_mul_of_nonneg_left (by linarith) hCW
  have huzw : u = (u - w) + w := (sub_add_cancel u w).symm
  have hcz : ∀ x ∈ U, ContDiffAt ℝ 2 (u - w) x := fun x hx ↦
    (hu.contDiffAt (hUo.mem_nhds hx)).sub (hwcd.contDiffAt (hUo.mem_nhds hx))
  have hcw : ∀ x ∈ U, ContDiffAt ℝ 2 w x := fun x hx ↦ hwcd.contDiffAt (hUo.mem_nhds hx)
  have hD2 : ∀ x ∈ U, iteratedFDeriv ℝ 2 u x =
      iteratedFDeriv ℝ 2 (u - w) x + iteratedFDeriv ℝ 2 w x := fun x hx ↦ by
    conv_lhs => rw [huzw]
    exact iteratedFDeriv_add_apply (hcz x hx) (hcw x hx)
  have hsub8 : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (1 / 8), 0 < x (Fin.last m) →
      x ∈ U := fun x hx hxn ↦ ⟨ball_subset_ball (by norm_num) hx, hxn⟩
  intro x hx hxn
  have hxU := hsub8 x hx hxn
  obtain ⟨hz1, hz2⟩ := hA1 x hx hxn
  refine ⟨?_, ?_, fun y hy hyn ↦ ?_⟩
  · have e : fderiv ℝ u x = fderiv ℝ (u - w) x + fderiv ℝ w x := by
      conv_lhs => rw [huzw]
      exact fderiv_add ((hcz x hxU).differentiableAt two_ne_zero) (hdw x hxU)
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have := (hwb x hxU).2.1
    nlinarith
  · rw [hD2 x hxU]
    refine (norm_add_le _ _).trans ?_
    have := (hwb x hxU).2.2
    nlinarith
  · have hyU := hsub8 y hy hyn
    rw [hD2 x hxU, hD2 y hyU]
    have hz3 := hA2 x hx hxn y hy hyn
    have hw3 := hwH.dist_le hxU hyU
    rw [dist_eq_norm, Real.coe_toNNReal _ hCWM] at hw3
    rw [← dist_eq_norm x y] at hz3
    have hd : 0 ≤ dist x y ^ (α : ℝ) := by positivity
    have e : iteratedFDeriv ℝ 2 (u - w) x + iteratedFDeriv ℝ 2 w x -
        (iteratedFDeriv ℝ 2 (u - w) y + iteratedFDeriv ℝ 2 w y) =
        (iteratedFDeriv ℝ 2 (u - w) x - iteratedFDeriv ℝ 2 (u - w) y) +
          (iteratedFDeriv ℝ 2 w x - iteratedFDeriv ℝ 2 w y) := by abel
    rw [e]
    refine (norm_add_le _ _).trans ?_
    have h1 := mul_le_mul_of_nonneg_right hAK hd
    have h2 := mul_le_mul_of_nonneg_right hWK hd
    nlinarith

end ReactionDiffusionLib.ObliqueProblem.Thm626
