/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.InverseCoeff
public import ReactionDiffusionLib.ParabolicOblique.Internal.Flatten.GlobalChart
public import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry

/-!
# Obliqueness in flattened coordinates

Flattening layer of the bounded-domain assembly. Let `(Ψ, Φ)` be a pair of global charts of a
`C^{1,1}` domain `Ω` at a boundary point (`exists_flat_chart_pair`): `Φ ∘ Ψ = id` on
`B_r(y₀)`, `Ψ ∘ Φ = id` on an open `W`, and `Ψ y ∈ Ω ↔ y_0 > 0` on `B_r(y₀)`. Then:

* `invCoeff_eq_of_comp`: `R(y) = DΨ(y)⁻¹` is the matrix of `DΦ(Ψ y)`,
  `R(y) m i = D_mΦ^i(Ψ y)`;
* `c1OutwardNormal_eq_flat`: on `W ∩ ∂Ω` the outward normal is `ν = −∇Φ^0/|∇Φ^0|`
  (the chart-independent normal `TauCeti.PDE.c1OutwardNormal`, computed in the chart by
  `TauCeti.PDE.c1OutwardNormal_eq_of_chart`);
* `oblique_flat_le`: if `δ ≤ |β · ν|` on `∂Ω`, then the normal component of the flattened
  boundary vector `β̃^i = Σ_k β^k R k i` satisfies `δ ≤ C M |β̃^0|` at the flat boundary points
  over `W`, where `M` bounds `DΨ` and `C` is the norm of `ℝ^d → EuclideanSpace` (sup norm to
  Euclidean norm);
* `sign_const_of_abs_ge`: a continuous function with `|f| ≥ δ > 0` on a preconnected set has a
  constant sign there (used with the connected flat boundary slice `ℝ × (B ∩ {y_0 = 0})`; the
  sign is normalised by multiplying the boundary condition by `−1`).

## References

- D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer, 2001, Section 6.2 (boundary flattening) and Section 6.7 (oblique derivative
  problems).
-/

@[expose] public section

namespace ReactionDiffusionLib.ParabolicOblique.Flatten

open MeasureTheory Filter Topology Set Function Metric ReactionDiffusionLib.Krylov
  ReactionDiffusionLib.ParabolicOblique.BoundaryStraightening
  ReactionDiffusionLib.ParabolicOblique.ChangeOfVariables
open scoped ENNReal NNReal Gradient

variable {d : ℕ}

/-! ### `R(y) = DΦ(Ψ y)` -/

/-- If `DΦ(Ψ y) ∘ DΨ(y) = id`, then `R(y) = DΨ(y)⁻¹` has entries `R(y) m i = D_mΦ^i(Ψ y)`. -/
theorem invCoeff_eq_of_comp {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)}
    {Ψ : (Fin d → ℝ) → Fin d → ℝ} {y : Fin d → ℝ}
    (h : (DΦ (Ψ y)).comp (DΨ y) = ContinuousLinearMap.id ℝ (Fin d → ℝ)) :
    invCoeff DΨ y = Matrix.of fun m i => dPhi DΦ m i (Ψ y) := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have e := congrArg (fun T => T (Pi.single i 1) j) h
  simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq] at e
  rw [clm_apply_eq_sum, Pi.single_apply] at e
  simpa [flatP, dPhi, eq_comm] using e

/-- The chain rule for `Φ ∘ Ψ = id` near `y`. -/
theorem comp_eq_id_of_eventually {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) {y : Fin d → ℝ} (h : ∀ᶠ z in 𝓝 y, Φ (Ψ z) = z) :
    (DΦ (Ψ y)).comp (DΨ y) = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
  have h1 : HasFDerivAt (fun z => Φ (Ψ z)) ((DΦ (Ψ y)).comp (DΨ y)) y :=
    (hΦ (Ψ y)).comp y (hΨ y)
  have h2 : HasFDerivAt (fun z => Φ (Ψ z)) (ContinuousLinearMap.id ℝ (Fin d → ℝ)) y :=
    (hasFDerivAt_id y).congr_of_eventuallyEq h
  exact h1.unique h2

/-! ### The outward normal in the chart -/

theorem contDiff_one_of_hasFDerivAt {Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : Continuous DΦ) : ContDiff ℝ 1 Φ := by
  have e : fderiv ℝ Φ = DΦ := funext fun x => (hΦ x).fderiv
  exact contDiff_one_iff_fderiv.2 ⟨fun x => (hΦ x).differentiableAt, e ▸ hDΦ⟩

/-- The `i`-th component of the gradient of `w ↦ Φ(w)^l` on `EuclideanSpace`. -/
theorem gradient_comp_apply {Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (l : Fin d) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (∇ (fun w : EuclideanSpace ℝ (Fin d) => Φ (WithLp.ofLp w) l) x) i =
      dPhi DΦ i l (WithLp.ofLp x) := by
  have hf : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) => Φ (WithLp.ofLp w) l)
      ((ContinuousLinearMap.proj l).comp ((DΦ (WithLp.ofLp x)).comp
        (euc d).toContinuousLinearMap)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).hasFDerivAt.comp x
      ((hΦ (WithLp.ofLp x)).comp x (euc d).hasFDerivAt)
  have h := EuclideanSpace.inner_single_right i (1 : ℝ) (∇ (fun w : EuclideanSpace ℝ (Fin d) =>
    Φ (WithLp.ofLp w) l) x)
  rw [inner_gradient_left, hf.fderiv] at h
  simp only [conj_trivial, one_mul] at h
  rw [← h]
  simp [dPhi, euc_apply]

/-- **The outward normal in a flattening chart.** On `W ∩ ∂Ω`, `ν = −g/|g|` with
`g = ∇(Φ^0 ∘ ofLp)`, whose components are `g_i = D_iΦ^0`. -/
theorem c1OutwardNormal_eq_flat (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hDΨ : Continuous DΨ) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x) (hDΦ : Continuous DΦ)
    {y₀ : Fin d → ℝ} {r : ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hWo : IsOpen W)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {x : EuclideanSpace ℝ (Fin d)}
    (hxW : x ∈ W) (hxf : x ∈ frontier Ω) :
    TauCeti.PDE.c1OutwardNormal hd Ω x =
      -(‖∇ (fun w : EuclideanSpace ℝ (Fin d) => Φ (WithLp.ofLp w) ⟨0, hd⟩) x‖⁻¹ •
        ∇ (fun w : EuclideanSpace ℝ (Fin d) => Φ (WithLp.ofLp w) ⟨0, hd⟩) x) := by
  have hr4 : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ r := fun y hy => by
    have h1 := hWsub y hy
    rw [mem_ball] at h1 ⊢
    have := dist_nonneg (x := y) (y := y₀)
    linarith
  set Φe : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w => WithLp.toLp 2 (Φ (WithLp.ofLp w))
  set Ψe : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun w => WithLp.toLp 2 (Ψ (WithLp.ofLp w))
  set V : Set (EuclideanSpace ℝ (Fin d)) := {w | WithLp.ofLp w ∈ ball y₀ r ∧ Ψe w ∈ W}
  have hΨc : Continuous Ψ := (contDiff_one_of_hasFDerivAt hΨ hDΨ).continuous
  have hΨecd : ContDiff ℝ 1 Ψe :=
    (euc d).symm.contDiff.comp ((contDiff_one_of_hasFDerivAt hΨ hDΨ).comp (euc d).contDiff)
  have hΦecd : ContDiff ℝ 1 Φe :=
    (euc d).symm.contDiff.comp ((contDiff_one_of_hasFDerivAt hΦ hDΦ).comp (euc d).contDiff)
  have hVo : IsOpen V :=
    (isOpen_ball.preimage (euc d).continuous).inter (hWo.preimage hΨecd.continuous)
  have hmapsΦ : MapsTo Φe W V := by
    intro w hw
    have e : Ψe (Φe w) = w := by
      simp only [Ψe, Φe]
      rw [hΨΦ w hw]
    refine ⟨?_, ?_⟩
    · have : WithLp.toLp 2 (Ψ (Φ (WithLp.ofLp w))) ∈ W := by rw [hΨΦ w hw]; exact hw
      exact hr4 _ this
    · rw [e]; exact hw
  have hmapsΨ : MapsTo Ψe V W := fun w hw => hw.2
  have hL : LeftInvOn Ψe Φe W := by
    intro w hw
    simp only [Ψe, Φe]
    rw [hΨΦ w hw]
  have hR : RightInvOn Ψe Φe V := by
    intro w hw
    simp only [Ψe, Φe]
    rw [hΦΨ _ hw.1]
  have hchart : ∀ w ∈ W, w ∈ Ω ↔ 0 < Φe w ⟨0, hd⟩ := by
    intro w hw
    have hy := hr4 (Φ (WithLp.ofLp w)) (by rw [hΨΦ w hw]; exact hw)
    have := hflat _ hy
    rw [hΨΦ w hw] at this
    exact this
  exact TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩo hWo hVo hmapsΦ hmapsΨ hL hR
    hΦecd.contDiffOn hΨecd.contDiffOn hchart hxW hxf

/-- Points of the flat boundary are boundary points. -/
theorem mem_frontier_of_flat (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) {Ψ : (Fin d → ℝ) → Fin d → ℝ} (hΨc : Continuous Ψ) {y₀ : Fin d → ℝ}
    {r : ℝ} (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    {y : Fin d → ℝ} (hy : y ∈ ball y₀ r) (hy0 : y ⟨0, hd⟩ = 0) :
    WithLp.toLp 2 (Ψ y) ∈ frontier Ω := by
  rw [hΩo.frontier_eq]
  refine ⟨?_, fun h => by have := (hflat y hy).1 h; linarith⟩
  set e : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  have hc : Continuous fun s : ℝ => WithLp.toLp 2 (Ψ (y + s • e)) :=
    (PiLp.continuous_toLp 2 _).comp (hΨc.comp (continuous_const.add
      (continuous_id.smul continuous_const)))
  have ht : Tendsto (fun s : ℝ => WithLp.toLp 2 (Ψ (y + s • e))) (𝓝[>] 0)
      (𝓝 (WithLp.toLp 2 (Ψ y))) := by
    have := hc.tendsto 0
    simp only [zero_smul, add_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto ht ?_
  have hb : ∀ᶠ s in 𝓝[>] (0 : ℝ), y + s • e ∈ ball y₀ r := by
    have hc' : Continuous fun s : ℝ => y + s • e :=
      continuous_const.add (continuous_id.smul continuous_const)
    have := (hc'.tendsto 0).eventually (isOpen_ball.mem_nhds (by simpa using hy))
    exact nhdsWithin_le_nhds this
  filter_upwards [hb, self_mem_nhdsWithin] with s hs hs0
  refine (hflat _ hs).2 ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e, Pi.single_eq_same, hy0]
  simpa using hs0

/-! ### The obliqueness bound -/

/-- **Obliqueness in flattened coordinates.** If `δ ≤ |β · ν|` on `∂Ω`, then at every flat
boundary point `y` over `W` (`Ψ y ∈ W ∩ ∂Ω`), the normal component
`β̃^0 = Σ_k β^k R(y) k 0` of the flattened boundary vector satisfies
`δ ≤ ‖e⁻¹‖ M |β̃^0|`, with `e : EuclideanSpace ℝ (Fin d) ≃ (Fin d → ℝ)` and `‖DΨ‖ ≤ M`. -/
theorem oblique_flat_le (hd : 0 < d) {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩo : IsOpen Ω) {Ψ Φ : (Fin d → ℝ) → Fin d → ℝ}
    {DΨ DΦ : (Fin d → ℝ) → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)} (hΨ : ∀ y, HasFDerivAt Ψ (DΨ y) y)
    (hDΨ : Continuous DΨ) {M : ℝ} (hM : ∀ y, ‖DΨ y‖ ≤ M) (hΦ : ∀ x, HasFDerivAt Φ (DΦ x) x)
    (hDΦ : Continuous DΦ) {y₀ : Fin d → ℝ} {r : ℝ} {W : Set (EuclideanSpace ℝ (Fin d))}
    (hflat : ∀ y ∈ ball y₀ r, WithLp.toLp 2 (Ψ y) ∈ Ω ↔ 0 < y ⟨0, hd⟩)
    (hΦΨ : ∀ y ∈ ball y₀ r, Φ (Ψ y) = y) (hWo : IsOpen W)
    (hWsub : ∀ y, WithLp.toLp 2 (Ψ y) ∈ W → y ∈ ball y₀ (r / 4))
    (hΨΦ : ∀ x ∈ W, Ψ (Φ (WithLp.ofLp x)) = WithLp.ofLp x) {δ : ℝ}
    {β : Fin d → ℝ × (Fin d → ℝ) → ℝ}
    (hobl : ∀ t : ℝ, ∀ x ∈ frontier Ω,
      δ ≤ |∑ i, β i (t, WithLp.ofLp x) * TauCeti.PDE.c1OutwardNormal hd Ω x i|)
    (t : ℝ) {y : Fin d → ℝ} (hyW : WithLp.toLp 2 (Ψ y) ∈ W)
    (hyf : WithLp.toLp 2 (Ψ y) ∈ frontier Ω) :
    δ ≤ ‖(euc d).symm.toContinuousLinearMap‖ * M *
      |∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, hd⟩| := by
  set x : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (Ψ y)
  set g := ∇ (fun w : EuclideanSpace ℝ (Fin d) => Φ (WithLp.ofLp w) ⟨0, hd⟩) x
  have hyB : y ∈ ball y₀ r := by
    have h1 := hWsub y hyW
    rw [mem_ball] at h1 ⊢
    have := dist_nonneg (x := y) (y := y₀)
    linarith
  have hcomp : (DΦ (Ψ y)).comp (DΨ y) = ContinuousLinearMap.id ℝ (Fin d → ℝ) :=
    comp_eq_id_of_eventually hΨ hΦ (Filter.eventually_of_mem (isOpen_ball.mem_nhds hyB) hΦΨ)
  have hR := invCoeff_eq_of_comp hcomp
  have hg : ∀ i, g i = dPhi DΦ i ⟨0, hd⟩ (Ψ y) := fun i => gradient_comp_apply hΦ _ x i
  -- `β̃^0 = Σ_k β^k g_k`
  have hβ : ∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, hd⟩ = ∑ k, β k (t, Ψ y) * g k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hR, hg]
    rfl
  -- `Σ_k g_k (DΨ(y) e_0)_k = 1`
  set w : Fin d → ℝ := DΨ y (Pi.single ⟨0, hd⟩ 1)
  have h1 : ∑ k, g k * w k = 1 := by
    have e := congrArg (fun T => T (Pi.single ⟨0, hd⟩ 1) ⟨0, hd⟩) hcomp
    simp only [ContinuousLinearMap.coe_comp, comp_apply, ContinuousLinearMap.coe_id', id_eq,
      Pi.single_eq_same] at e
    rw [clm_apply_eq_sum] at e
    rw [← e]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hg, mul_comm]
    rfl
  -- `1 ≤ ‖g‖ ‖w‖₂`
  have hin : ∑ k, g k * w k = inner ℝ g ((euc d).symm w) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [mul_comm]
  have hw2 : ‖(euc d).symm w‖ ≤ ‖(euc d).symm.toContinuousLinearMap‖ * M := by
    refine ((euc d).symm.toContinuousLinearMap.le_opNorm w).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    exact ((DΨ y).le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (norm_single_le _)).trans (hM y))
  have hCS : 1 ≤ ‖g‖ * ‖(euc d).symm w‖ := by
    rw [← h1, hin]
    exact (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hg0 : 0 < ‖g‖ := by
    rcases (norm_nonneg g).lt_or_eq with h | h
    · exact h
    · rw [← h, zero_mul] at hCS; linarith
  -- `δ ≤ |β · ν| = ‖g‖⁻¹ |Σ β g|`
  have hν := c1OutwardNormal_eq_flat hd hΩo hΨ hDΨ hΦ hDΦ hflat hΦΨ hWo hWsub hΨΦ hyW hyf
  have hδ := hobl t x hyf
  rw [hν] at hδ
  have e2 : ∑ i, β i (t, WithLp.ofLp x) * (-(‖g‖⁻¹ • g)) i =
      -(‖g‖⁻¹ * ∑ k, β k (t, Ψ y) * g k) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e2, abs_neg, abs_mul, abs_of_pos (inv_pos.2 hg0), ← hβ] at hδ
  have hS0 : 0 ≤ |∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, hd⟩| := abs_nonneg _
  calc δ ≤ ‖g‖⁻¹ * |∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, hd⟩| := hδ
    _ ≤ ‖(euc d).symm w‖ * |∑ k, β k (t, Ψ y) * invCoeff DΨ y k ⟨0, hd⟩| := by
      refine mul_le_mul_of_nonneg_right ?_ hS0
      rw [inv_le_iff_one_le_mul₀ hg0, mul_comm]
      exact hCS
    _ ≤ _ := mul_le_mul_of_nonneg_right hw2 hS0

/-! ### Sign normalisation -/

/-- **Constant sign.** A function continuous on a preconnected set `S` with `|f| ≥ δ > 0` on `S`
is either `≥ δ` on all of `S` or `≤ −δ` on all of `S`. -/
theorem sign_const_of_abs_ge {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : IsPreconnected S) {f : X → ℝ} (hf : ContinuousOn f S) {δ : ℝ} (hδ : 0 < δ)
    (hfδ : ∀ x ∈ S, δ ≤ |f x|) : (∀ x ∈ S, δ ≤ f x) ∨ ∀ x ∈ S, f x ≤ -δ := by
  by_contra hne
  simp only [not_or, not_forall, not_le, exists_prop] at hne
  obtain ⟨⟨a, ha, hfa⟩, ⟨b, hb, hfb⟩⟩ := hne
  have ha' : f a ≤ -δ := by
    rcases le_abs'.1 (hfδ a ha) with h | h
    · exact h
    · linarith
  have hb' : δ ≤ f b := by
    rcases le_abs'.1 (hfδ b hb) with h | h
    · linarith
    · exact h
  obtain ⟨c, hc, hfc⟩ := hS.intermediate_value ha hb hf
    (show (0 : ℝ) ∈ Icc (f a) (f b) from ⟨by linarith, by linarith⟩)
  have := hfδ c hc
  rw [hfc, abs_zero] at this
  linarith

end ReactionDiffusionLib.ParabolicOblique.Flatten

end
