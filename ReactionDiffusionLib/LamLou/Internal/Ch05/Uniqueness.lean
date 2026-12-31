/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch05.Necessity

/-!
# Uniqueness of the positive logistic equilibrium (Lam–Lou, Theorem 5.2.2(2))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 101,
Theorem 5.2.2(2): "If `μ_1 < 0`, then (5.11) has a unique positive equilibrium `θ_d`." This file
proves the uniqueness, for a general operator `L = -aⁱʲDᵢⱼ - bⁱDᵢ - m` with oblique boundary
operator `B = pⁱDᵢ + p₀` (Remark 5.2.3) and a heterogeneous crowding coefficient `g > 0`; the
equilibria are encoded as in `ReactionDiffusionLib.LamLou.Internal.Ch05.Necessity`.

The book's proof (p. 102) integrates by parts between the maximal and minimal equilibria. Here,
for positive equilibria `θ₁`, `θ₂`, let `k = max_{Ω̄} θ₁/θ₂`, attained at `x₀`, and suppose
`k > 1`. Then `v = θ₁ - kθ₂ ≤ 0`, `v(x₀) = 0`, and with `c' = m - g(θ₁ + kθ₂)`
`aⁱʲDᵢⱼv + bⁱDᵢv + c'v = g k (k - 1) θ₂² > 0` in `Ω`,
while `Bv = 0` on `∂Ω`. The strong maximum principle and Hopf's lemma
(`Comparison.eq_zero_of_touch`) give `v ≡ 0`, which contradicts the strict inequality. Hence
`k ≤ 1`, i.e. `θ₁ ≤ θ₂`; by symmetry `θ₁ = θ₂`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.le_of_isEquilibrium`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.eq_of_isEquilibrium`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 5.2.2 and Remark 5.2.3, pp. 101–102.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- `L` is linear on functions of class `C²` near the point. -/
theorem nonDivergenceOp_lin_of_contDiffOn
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {f g : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiffOn ℝ 2 f U) (hg : ContDiffOn ℝ 2 g U)
    (s t : ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ U) :
    nonDivergenceOp a b c (fun y => s * f y + t * g y) x =
      s * nonDivergenceOp a b c f x + t * nonDivergenceOp a b c g x := by
  obtain ⟨r1, hr1, -, f', hf', hff'⟩ := exists_contDiff_eventuallyEq hU hx hf
  obtain ⟨r2, hr2, -, g', hg', hgg'⟩ := exists_contDiff_eventuallyEq hU hx hg
  have e1 := hff' x (mem_ball_self hr1)
  have e2 := hgg' x (mem_ball_self hr2)
  have hev : (fun y => s * f y + t * g y) =ᶠ[𝓝 x] fun y => s * f' y + t * g' y := by
    filter_upwards [e1, e2] with y h1 h2
    rw [h1, h2]
  rw [nonDivergenceOp_congr a b c hev, nonDivergenceOp_lin a b c hf' hg',
    nonDivergenceOp_congr a b c e1, nonDivergenceOp_congr a b c e2]

/-- **Classical subsolutions** of `-aⁱʲDᵢⱼw - bⁱDᵢw - cw ≤ 0` in `Ω`, `Bw = pⁱDᵢw + p₀w ≤ 0` on
`∂Ω`: `w ∈ C²(Ω) ∩ C(Ω̄)` whose derivative extends continuously to `Ω̄` (as in
`IsObliqueClassicalSolution`). -/
@[expose] def IsClassicalSub (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p0 : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧
    ∃ Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ContinuousOn Dw (closure Ω) ∧ Set.EqOn Dw (fderiv ℝ w) Ω ∧
      (∀ x ∈ Ω, -nonDivergenceOp a b c w x ≤ 0) ∧
      ∀ x ∈ frontier Ω, Dw x (p x) + p0 x * w x ≤ 0

/-- **Classical supersolutions** of `-aⁱʲDᵢⱼw - bⁱDᵢw - cw ≥ 0` in `Ω`, `Bw ≥ 0` on `∂Ω`. -/
@[expose] def IsClassicalSuper (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p0 : EuclideanSpace ℝ (Fin n) → ℝ) (w : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ContDiffOn ℝ 2 w Ω ∧ ContinuousOn w (closure Ω) ∧
    ∃ Dw : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      ContinuousOn Dw (closure Ω) ∧ Set.EqOn Dw (fderiv ℝ w) Ω ∧
      (∀ x ∈ Ω, 0 ≤ -nonDivergenceOp a b c w x) ∧
      ∀ x ∈ frontier Ω, 0 ≤ Dw x (p x) + p0 x * w x

/-- A classical solution of `L w = 0 · w`, `B w = 0` is a classical subsolution. -/
theorem isClassicalSub_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsObliqueClassicalSolution Ω a b c p p0 0 w) :
    IsClassicalSub Ω a b c p p0 w := by
  obtain ⟨hC, hc, D, hDc, hDeq, hL, hB⟩ := hw
  exact ⟨hC, hc, D, hDc, hDeq, fun x hx => by rw [hL x hx, zero_mul],
    fun x hx => (hB x hx).le⟩

/-- A classical solution of `L w = 0 · w`, `B w = 0` is a classical supersolution. -/
theorem isClassicalSuper_of_classical {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 w : EuclideanSpace ℝ (Fin n) → ℝ} (hw : IsObliqueClassicalSolution Ω a b c p p0 0 w) :
    IsClassicalSuper Ω a b c p p0 w := by
  obtain ⟨hC, hc, D, hDc, hDeq, hL, hB⟩ := hw
  exact ⟨hC, hc, D, hDc, hDeq, fun x hx => by rw [hL x hx, zero_mul],
    fun x hx => (hB x hx).ge⟩

/-- **Comparison of classical sub- and supersolutions of the logistic equation.** In the
standing setting with zeroth-order coefficient `m`, let `g > 0` in `Ω` be continuous on `Ω̄`, let
`θ₁` be a classical subsolution and `θ₂ > 0` on `Ω̄` a classical supersolution of
`-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`, `Bθ = 0` on `∂Ω`. Then `θ₁ ≤ θ₂` on `Ω̄`. -/
theorem le_of_isClassicalSub_of_isClassicalSuper {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {g θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (h₁ : IsClassicalSub Ω a b (fun x => m x - g x * θ₁ x) p p0 θ₁)
    (h₂ : IsClassicalSuper Ω a b (fun x => m x - g x * θ₂ x) p p0 θ₂)
    (h₂pos : ∀ x ∈ closure Ω, 0 < θ₂ x) :
    ∀ x ∈ closure Ω, θ₁ x ≤ θ₂ x := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hset.1).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hset.1).2.nonempty
  obtain ⟨hC1, hc1, D1, hD1c, hD1eq, hL1, hB1⟩ := h₁
  obtain ⟨hC2, hc2, D2, hD2c, hD2eq, hL2, hB2⟩ := h₂
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn ⟨x₁, subset_closure hx₁⟩
    (hc1.div hc2 fun x hx => (h₂pos x hx).ne')
  set k := θ₁ x₀ / θ₂ x₀ with hkdef
  have hle : ∀ x ∈ closure Ω, θ₁ x ≤ k * θ₂ x := fun x hx => by
    have := hmax hx
    simp only [mem_ofPred_eq, Pi.div_apply] at this
    rwa [div_le_iff₀ (h₂pos x hx)] at this
  have hx₀eq : θ₁ x₀ = k * θ₂ x₀ := (div_mul_cancel₀ _ (h₂pos x₀ hx₀).ne').symm
  by_cases hk : k ≤ 1
  · intro x hx
    have := hle x hx
    nlinarith [h₂pos x hx]
  push Not at hk
  have hk0 : 0 < k := by linarith
  -- `v = θ₁ - k θ₂` and the zeroth-order coefficient `c' = m - g(θ₁ + kθ₂)`
  set v : EuclideanSpace ℝ (Fin n) → ℝ := fun y => 1 * θ₁ y + (-k) * θ₂ y with hv
  set c' : EuclideanSpace ℝ (Fin n) → ℝ := fun x => m x - g x * (θ₁ x + k * θ₂ x) with hc'
  have hc'c : ContinuousOn c' (closure Ω) :=
    hset.2.2.2.1.sub (hg.mul (hc1.add (continuousOn_const.mul hc2)))
  obtain ⟨γ, hγ⟩ := hcpt.exists_bound_of_continuousOn hc'c
  have hvc : ContinuousOn v (closure Ω) :=
    (continuousOn_const.mul hc1).add (continuousOn_const.mul hc2)
  -- the key inequality `L' v ≥ g k (k - 1) θ₂²` in `Ω`
  have hkey : ∀ x ∈ Ω, g x * k * (k - 1) * θ₂ x ^ 2 ≤ nonDivergenceOp a b c' v x := by
    intro x hx
    rw [nonDivergenceOp_lin_of_contDiffOn a b c' hΩo hC1 hC2 1 (-k) hx,
      nonDivergenceOp_change_c a b c' (fun x => m x - g x * θ₁ x) θ₁ x,
      nonDivergenceOp_change_c a b c' (fun x => m x - g x * θ₂ x) θ₂ x]
    have e1 := hL1 x hx
    have e2 := mul_nonneg hk0.le (hL2 x hx)
    simp only [hc']
    nlinarith
  have hfd : ∀ {θ : EuclideanSpace ℝ (Fin n) → ℝ}
      {D : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ},
      ContDiffOn ℝ 2 θ Ω → Set.EqOn D (fderiv ℝ θ) Ω → ∀ x ∈ Ω, HasFDerivAt θ
        (∑ i, D x (EuclideanSpace.single i 1) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
    intro θ D hC hDeq x hx
    refine ((hC.differentiableOn (by norm_num) x hx).differentiableAt
      (hΩo.mem_nhds hx)).hasFDerivAt.congr_fderiv ?_
    rw [← hDeq hx]
    exact eq_sum_smul_proj _
  have hzero : ∀ x ∈ closure Ω, v x = 0 := by
    refine eq_zero_of_touch (c' := c') (γ := γ) hset
      (fun x hx => by simpa [Real.norm_eq_abs] using hγ x (subset_closure hx)) hvc
      (fun x hx => by simp only [hv]; linarith [hle x hx]) hx₀
      (by simp only [hv]; rw [hx₀eq]; ring) (fun x hx => ?_) (fun hfr => ?_)
    · refine ⟨v, ?_, Filter.Eventually.of_forall fun _ => le_rfl, rfl, ?_⟩
      · exact ((contDiffOn_const.mul hC1).add (contDiffOn_const.mul hC2)).contDiffAt
          (hΩo.mem_nhds hx)
      · refine le_trans ?_ (hkey x hx)
        have := hg_pos x hx
        have : 0 < k - 1 := by linarith
        positivity
    · refine ⟨1, one_pos, v, fun i y => 1 * D1 y (EuclideanSpace.single i 1) +
          (-k) * D2 y (EuclideanSpace.single i 1),
        hvc.mono inter_subset_left, fun i => ?_, fun y hy => ?_,
        fun _ _ => le_rfl, by simp only [hv]; rw [hx₀eq]; ring, ?_⟩
      · exact ((continuousOn_const.mul (hD1c.clm_apply continuousOn_const)).add
          (continuousOn_const.mul (hD2c.clm_apply continuousOn_const))).mono inter_subset_left
      · exact hasFDerivAt_lin (Du := fun i y => D1 y (EuclideanSpace.single i 1))
          (Dv := fun i y => D2 y (EuclideanSpace.single i 1))
          (hfd hC1 hD1eq y hy.1) (hfd hC2 hD2eq y hy.1) 1 (-k)
      · rw [sum_mul_lin, sum_mul_apply_single, sum_mul_apply_single]
        have e1 := hB1 x₀ hfr
        have e2 := mul_nonneg hk0.le (hB2 x₀ hfr)
        have e3 : p0 x₀ * θ₁ x₀ = k * (p0 x₀ * θ₂ x₀) := by rw [hx₀eq]; ring
        nlinarith
  -- contradiction at an interior point
  have hev : v =ᶠ[𝓝 x₁] fun _ => 0 :=
    Filter.eventually_of_mem (hΩo.mem_nhds hx₁) fun y hy => hzero y (subset_closure hy)
  have h0 := hkey x₁ hx₁
  have hz : nonDivergenceOp a b c' (fun _ => (0 : ℝ)) x₁ = 0 := by
    simp
  rw [nonDivergenceOp_congr a b c' hev, hz] at h0
  have := hg_pos x₁ hx₁
  have := h₂pos x₁ (subset_closure hx₁)
  have : 0 < k - 1 := by linarith
  have : 0 < g x₁ * k * (k - 1) * θ₂ x₁ ^ 2 := by positivity
  linarith

/-- **Comparison of positive equilibria.** In the standing setting with zeroth-order coefficient
`m`, let `g > 0` in `Ω` be continuous on `Ω̄`, and let `θ₁`, `θ₂` be classical solutions
of `-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`, `Bθ = 0` on `∂Ω`, with `θ₂ > 0` on `Ω̄`. Then
`θ₁ ≤ θ₂` on `Ω̄`. -/
theorem le_of_isEquilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {g θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (h₁ : IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ₁ x) p p0 0 θ₁)
    (h₂ : IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ₂ x) p p0 0 θ₂)
    (h₂pos : ∀ x ∈ closure Ω, 0 < θ₂ x) :
    ∀ x ∈ closure Ω, θ₁ x ≤ θ₂ x :=
  le_of_isClassicalSub_of_isClassicalSuper hset hg hg_pos (isClassicalSub_of_classical h₁)
    (isClassicalSuper_of_classical h₂) h₂pos

/-- **Lam–Lou, Theorem 5.2.2(2), uniqueness of the positive equilibrium** (general `L`, `B` as in
Remark 5.2.3, heterogeneous `g > 0`). Two nonnegative nontrivial classical solutions `θ₁`, `θ₂`
of `-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`, `Bθ = 0` on `∂Ω`, with `g` continuous and positive on
`Ω̄`, coincide on `Ω̄`. -/
theorem eq_of_isEquilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {g θ₁ θ₂ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x)
    (h₁ : IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ₁ x) p p0 0 θ₁)
    (h₂ : IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ₂ x) p p0 0 θ₂)
    (h₁_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ₁ x) (h₁_ne : ∃ x ∈ closure Ω, θ₁ x ≠ 0)
    (h₂_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ₂ x) (h₂_ne : ∃ x ∈ closure Ω, θ₂ x ≠ 0) :
    ∀ x ∈ closure Ω, θ₁ x = θ₂ x := by
  have h₁pos := pos_of_classical (isObliqueEllipticSetting_change_c hset
    (hset.2.2.2.1.sub (hg.mul h₁.2.1))) h₁ h₁_nonneg h₁_ne
  have h₂pos := pos_of_classical (isObliqueEllipticSetting_change_c hset
    (hset.2.2.2.1.sub (hg.mul h₂.2.1))) h₂ h₂_nonneg h₂_ne
  have hg' : ∀ x ∈ Ω, 0 < g x := fun x hx => hg_pos x (subset_closure hx)
  intro x hx
  exact le_antisymm (le_of_isEquilibrium hset hg hg' h₁ h₂ h₂pos x hx)
    (le_of_isEquilibrium hset hg hg' h₂ h₁ h₁pos x hx)

/-- **Lam–Lou, Theorem 5.2.2(2), the bound (5.14)** "`0 < θ_d(x) ≤ sup_Ω m`", for heterogeneous
`g`: if `M > 0` and `m ≤ gM` in `Ω`, every classical subsolution `θ` of
`-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)`, `Bθ = 0` (in particular every equilibrium) satisfies `θ ≤ M` on
`Ω̄` (`M` is a classical supersolution, since `p₀ ≥ 0` on `∂Ω`). For `g ≡ 1` and
`M = sup_Ω m > 0` this is the upper bound of (5.14). -/
theorem le_const_of_isClassicalSub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {g θ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    (hθ : IsClassicalSub Ω a b (fun x => m x - g x * θ x) p p0 θ) {M : ℝ} (hM : 0 < M)
    (hmM : ∀ x ∈ Ω, m x ≤ g x * M) :
    ∀ x ∈ closure Ω, θ x ≤ M := by
  have hsup : IsClassicalSuper Ω a b (fun x => m x - g x * (fun _ => M) x) p p0 fun _ => M := by
    refine ⟨contDiffOn_const, continuousOn_const, 0, continuousOn_const, fun x _ => ?_,
      fun x hx => ?_, fun x hx => ?_⟩
    · simp
    · have h1 := hmM x hx
      have h2 : (m x - g x * M) * M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hM.le
      simpa [nonDivergenceOp_def] using h2
    · simpa using mul_nonneg (hset.2.2.2.2.2.2 x hx) hM.le
  exact le_of_isClassicalSub_of_isClassicalSuper hset hg hg_pos hθ hsup fun _ _ => hM

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
