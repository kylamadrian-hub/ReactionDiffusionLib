/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LVTravelingWaves.CorrectorRightHandSides
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

/-!
# The corrector fixed point on a half-line

On pairs `(u, v)` of bounded continuous functions, with `p = ω_P u`, `q = M ω_Q v`, the map

    u ↦ S_P[Fone u v]/ω_P,   v ↦ S_Q[Ftwo u v]/(M ω_Q)

(evaluated at `max ξ X`) is a contraction with constant `1/2` once `M` and `X` are large. Its fixed
point gives `ω_P u = S_P[correctorRhsP u v]` and `M ω_Q v = S_Q[correctorRhsQ u v]` on `[X, ∞)`.
-/

public section

namespace ReactionDiffusionLib.LV

open ReactionDiffusionLib.ODE
open Set MeasureTheory Real
open scoped BoundedContinuousFunction

/-- The `P` component of the map, at `max ξ X`. -/
@[expose] noncomputable def contractionP (lam Lam X : ℝ) (F : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  correctorSolP lam Lam X F (max ξ X) / weightP lam (max ξ X)

/-- The `Q` component of the map, at `max ξ X`. -/
@[expose] noncomputable def contractionQ (lam γ ρ d X M : ℝ) (G : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  correctorSolQ γ ρ d X G (max ξ X) / (M * weightQ lam γ (max ξ X))

private theorem continuous_outP {lam Lam X : ℝ} {F : ℝ → ℝ} (hX : 0 ≤ X) (hF : Continuous F) :
    Continuous (contractionP lam Lam X F) := by
  unfold contractionP
  have hS : Continuous (correctorSolP lam Lam X F) :=
    continuous_iff_continuousAt.2 fun ξ => (hasDerivAt_correctorSolP hF ξ).continuousAt
  have hm : Continuous fun ξ : ℝ => max ξ X := continuous_id.max continuous_const
  exact (hS.comp hm).div ((continuous_weightP lam).comp hm) fun ξ =>
    (weightP_pos (le_trans hX (le_max_right ξ X))).ne'

private theorem continuous_outQ {lam γ ρ d X M : ℝ} {G : ℝ → ℝ} (hX : 0 ≤ X) (hM : 0 < M)
    (hG : Continuous G) (hi : IntegrableOn (fun s => exp (-(ρ * s)) * G s) (Ioi X)) :
    Continuous (contractionQ lam γ ρ d X M G) := by
  unfold contractionQ
  have hS : Continuous (correctorSolQ γ ρ d X G) :=
    continuous_iff_continuousAt.2 fun ξ => (hasDerivAt_correctorSolQ hG hi ξ).continuousAt
  have hm : Continuous fun ξ : ℝ => max ξ X := continuous_id.max continuous_const
  exact (hS.comp hm).div (continuous_const.mul ((continuous_weightQ lam γ).comp hm)) fun ξ =>
    (mul_pos hM (weightQ_pos (le_trans hX (le_max_right ξ X)))).ne'

/-- `|a / w| ≤ C` from `|a| ≤ C w`, `w > 0`. -/
private theorem abs_div_le_of {a w C : ℝ} (hw : 0 < w) (h : |a| ≤ C * w) : |a / w| ≤ C := by
  rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]; exact h

theorem exists_contraction_fixedPoint {lam Lam γ ρ d θ K X Cω μ δ M CP εP CQ εQ : ℝ}
    {f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂ : ℝ → ℝ}
    (hlam : 0 < lam) (hLam : lam < Lam) (hγ : 0 < γ) (hρ : 0 < ρ) (hd : 0 < d) (hθ : 0 < θ)
    (hK : 0 ≤ K) (hX : 0 ≤ X) (hCω : 0 ≤ Cω) (hM : 0 < M) (hδμ : δ ≤ μ) (hδθ : δ ≤ θ / 2)
    (cf₁ : Continuous f₁) (cf₂ : Continuous f₂) (c₁₁ : Continuous k₁₁) (c₁₂ : Continuous k₁₂)
    (c₂₁ : Continuous k₂₁) (c₂₂ : Continuous k₂₂)
    (hcb : CorrectorCoeffBounds lam γ θ K X f₁ f₂ k₁₁ k₁₂ k₂₁ k₂₂)
    (hω : ∀ s, 0 ≤ s → weightQ lam γ s ≤ Cω * exp (-(μ * s)))
    (hP : ∀ (ξ₀ ξ H₁ H₂ : ℝ) (h : ℝ → ℝ), 0 ≤ ξ₀ → ξ₀ ≤ ξ → 0 ≤ H₁ → 0 ≤ H₂ → Continuous h →
      (∀ s, ξ₀ ≤ s → |h s| ≤ H₁ * exp (-(lam * s)) + H₂ * exp (-((lam + δ) * s))) →
      |halfLineConv lam ξ₀ h ξ| + |halfLineConv Lam ξ₀ h ξ| ≤ CP * (H₁ + H₂ * exp
          (-(εP * ξ₀))) * weightP lam ξ)
    (hQ : ∀ (ξ₀ ξ H₁ H₂ H₃ : ℝ) (h : ℝ → ℝ), 0 ≤ ξ₀ → ξ₀ ≤ ξ → 0 ≤ H₁ → 0 ≤ H₂ → 0 ≤ H₃ →
      Continuous h →
      (∀ s, ξ₀ ≤ s → |h s| ≤ H₁ * ((1 + s) * exp (-(lam * s))) + H₂ * nuStar lam γ s +
        H₃ * (exp (-(θ * s)) * weightQ lam γ s)) →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * h s) (Ioi ξ) ∧
      |halfLineConv γ ξ₀ h ξ| + |tailConv ρ h ξ| ≤ CQ * (H₁ + H₂ + H₃ *
          exp (-(εQ * ξ₀))) * weightQ lam γ ξ)
    (hsm1 : (1 + Lam) / (Lam - lam) * (CP * (K * Cω * M + K * couplingConst θ)) * exp (-(εP * X)) ≤
      1 / 2)
    (hsm2 : (1 + γ + ρ) / (d * (ρ + γ)) * CQ * K / M ≤ 1 / 4)
    (hsm3 : (1 + γ + ρ) / (d * (ρ + γ)) * CQ * K * exp (-(εQ * X)) ≤ 1 / 4) :
    ∃ u v : ℝ → ℝ, Continuous u ∧ Continuous v ∧ (∃ A, ∀ s, |u s| ≤ A) ∧
      (∃ B, ∀ s, |v s| ≤ B) ∧
      ∀ ξ, X ≤ ξ → weightP lam ξ * u ξ = correctorSolP lam Lam X
          (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) ξ ∧
        M * weightQ lam γ ξ * v ξ = correctorSolQ γ ρ d X
            (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) ξ := by
  set AP := (1 + Lam) / (Lam - lam) with hAP
  set AQ := (1 + γ + ρ) / (d * (ρ + γ)) with hAQ
  have hk : 0 < Lam - lam := by linarith
  have hAP0 : 0 ≤ AP := div_nonneg (by linarith) hk.le
  have hAQ0 : 0 ≤ AQ := div_nonneg (by linarith) (by positivity)
  have hcθ := couplingConst_nonneg θ hθ
  -- estimates for one pair
  have estP : ∀ u v : ℝ → ℝ, Continuous u → Continuous v → ∀ A B, (∀ s, |u s| ≤ A) →
      (∀ s, |v s| ≤ B) → ∀ ξ, X ≤ ξ →
      |correctorSolP lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) ξ| ≤
        AP * (CP * (K + (K * Cω * M * B + K * couplingConst θ * A) * exp (-(εP * X)))) *
          weightP lam ξ := by
    intro u v hu hv A B hA hB ξ hξ
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have h1 := abs_correctorSolP_add_le (X := X)
        (h := correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) hlam hLam ξ
    have hH : 0 ≤ K * Cω * M * B + K * couplingConst θ * A := by
      have := mul_nonneg (mul_nonneg hK hcθ) hA0
      have := mul_nonneg (mul_nonneg (mul_nonneg hK hCω) hM.le) hB0
      linarith
    have h2 := hP X ξ K (K * Cω * M * B + K * couplingConst θ * A) _ hX hξ hK hH
      (continuous_correctorRhsP cf₁ c₁₁ c₁₂ hu hv)
      (fun s hs => correctorRhsP_le hX hcb hK hCω hM.le hθ hδμ hδθ hω hA hB s hs)
    have h3 := abs_nonneg (correctorSolP' lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) ξ)
    calc _ ≤ AP * (|halfLineConv lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) ξ| +
          |halfLineConv Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) ξ|) := by linarith
      _ ≤ AP * (CP * (K + (K * Cω * M * B + K * couplingConst θ * A) * exp (-(εP * X))) *
          weightP lam ξ) := mul_le_mul_of_nonneg_left h2 hAP0
      _ = _ := by ring
  have estQ : ∀ u v : ℝ → ℝ, Continuous u → Continuous v → ∀ A B, (∀ s, |u s| ≤ A) →
      (∀ s, |v s| ≤ B) → ∀ ξ, X ≤ ξ →
      IntegrableOn (fun s => exp (ρ * (ξ - s)) * correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s) (Ioi ξ) ∧
      |correctorSolQ γ ρ d X (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) ξ| ≤
        AQ * (CQ * (K * A + K + K * M * B * exp (-(εQ * X)))) * weightQ lam γ ξ := by
    intro u v hu hv A B hA hB ξ hξ
    have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA 0)
    have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
    have h1 := abs_correctorSolQ_add_le (X := X)
        (h := correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) hd hγ hρ ξ
    obtain ⟨hi, h2⟩ := hQ X ξ (K * A) K (K * M * B) _ hX hξ (mul_nonneg hK hA0) hK
      (mul_nonneg (mul_nonneg hK hM.le) hB0)
      (continuous_correctorRhsQ cf₂ c₂₁ c₂₂ hu hv)
          (fun s hs => correctorRhsQ_le hX hcb hM.le hA hB s hs)
    refine ⟨hi, ?_⟩
    have h3 := abs_nonneg (correctorSolQ' γ ρ d X (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) ξ)
    calc _ ≤ AQ * (|halfLineConv γ X (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) ξ| +
          |tailConv ρ (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) ξ|) := by linarith
      _ ≤ AQ * (CQ * (K * A + K + K * M * B * exp (-(εQ * X))) * weightQ lam γ ξ) :=
        mul_le_mul_of_nonneg_left h2 hAQ0
      _ = _ := by ring
  have lipP : ∀ u v u' v' : ℝ → ℝ, Continuous u → Continuous v → Continuous u' →
      Continuous v' → ∀ D, (∀ s, |u s - u' s| ≤ D) → (∀ s, |v s - v' s| ≤ D) → ∀ ξ, X ≤ ξ →
      |correctorSolP lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v) ξ -
        correctorSolP lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v') ξ| ≤
        AP * (CP * (K * Cω * M + K * couplingConst θ)) * exp (-(εP * X)) * D * weightP lam ξ := by
    intro u v u' v' hu hv hu' hv' D hdu hdv ξ hξ
    have hD : 0 ≤ D := (abs_nonneg _).trans (hdu 0)
    have hc1 := continuous_correctorRhsP (lam := lam) (γ := γ) (M := M) cf₁ c₁₁ c₁₂ hu hv
    have hc2 := continuous_correctorRhsP (lam := lam) (γ := γ) (M := M) cf₁ c₁₁ c₁₂ hu' hv'
    rw [← correctorSolP_sub hc1 hc2]
    have h1 := abs_correctorSolP_add_le (X := X)
      (h := fun s => correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s -
          correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v' s)
      hlam hLam ξ
    have hH : 0 ≤ K * Cω * M * D + K * couplingConst θ * D := by
      have := mul_nonneg (mul_nonneg hK hcθ) hD
      have := mul_nonneg (mul_nonneg (mul_nonneg hK hCω) hM.le) hD
      linarith
    have h2 := hP X ξ 0 (K * Cω * M * D + K * couplingConst θ * D) _ hX hξ le_rfl hH
      (hc1.sub hc2)
          (fun s hs => correctorRhsP_sub_le hX hcb hK hCω hM.le hθ hδμ hδθ hω hdu hdv s hs)
    have h3 := abs_nonneg (correctorSolP' lam Lam X
      (fun s => correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s -
          correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v' s) ξ)
    have hω0 := (weightP_pos (lam := lam) (le_trans hX hξ)).le
    calc _ ≤ AP * (|halfLineConv lam X (fun s => correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s -
            correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v' s) ξ| +
          |halfLineConv Lam X (fun s => correctorRhsP f₁ k₁₁ k₁₂ lam γ M u v s -
            correctorRhsP f₁ k₁₁ k₁₂ lam γ M u' v' s) ξ|) := by linarith
      _ ≤ AP * (CP * (0 + (K * Cω * M * D + K * couplingConst θ * D) * exp (-(εP * X))) *
          weightP lam ξ) := mul_le_mul_of_nonneg_left h2 hAP0
      _ = _ := by ring
  have lipQ : ∀ u v u' v' : ℝ → ℝ, Continuous u → Continuous v → Continuous u' →
      Continuous v' → ∀ A B A' B', (∀ s, |u s| ≤ A) → (∀ s, |v s| ≤ B) →
      (∀ s, |u' s| ≤ A') → (∀ s, |v' s| ≤ B') →
      ∀ D, (∀ s, |u s - u' s| ≤ D) → (∀ s, |v s - v' s| ≤ D) → ∀ ξ, X ≤ ξ →
      |correctorSolQ γ ρ d X (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v) ξ -
        correctorSolQ γ ρ d X (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v') ξ| ≤
        AQ * (CQ * (K * D + 0 + K * M * D * exp (-(εQ * X)))) * weightQ lam γ ξ := by
    intro u v u' v' hu hv hu' hv' A B A' B' hA hB hA' hB' D hdu hdv ξ hξ
    have hD : 0 ≤ D := (abs_nonneg _).trans (hdu 0)
    have hc1 := continuous_correctorRhsQ (lam := lam) (γ := γ) (M := M) cf₂ c₂₁ c₂₂ hu hv
    have hc2 := continuous_correctorRhsQ (lam := lam) (γ := γ) (M := M) cf₂ c₂₁ c₂₂ hu' hv'
    have i1 := (estQ u v hu hv A B hA hB ξ hξ).1
    have i2 := (estQ u' v' hu' hv' A' B' hA' hB' ξ hξ).1
    rw [← correctorSolQ_sub hc1 hc2 i1 i2]
    have h1 := abs_correctorSolQ_add_le (X := X)
      (h := fun s => correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s -
          correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v' s)
      hd hγ hρ ξ
    obtain ⟨-, h2⟩ := hQ X ξ (K * D) 0 (K * M * D) _ hX hξ (mul_nonneg hK hD) le_rfl
      (mul_nonneg (mul_nonneg hK hM.le) hD) (hc1.sub hc2)
      (fun s hs => correctorRhsQ_sub_le hX hcb hM.le hdu hdv s hs)
    have h3 := abs_nonneg (correctorSolQ' γ ρ d X
      (fun s => correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s -
          correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v' s) ξ)
    calc _ ≤ AQ * (|halfLineConv γ X (fun s => correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s -
            correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v' s) ξ| +
          |tailConv ρ (fun s => correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u v s -
            correctorRhsQ f₂ k₂₁ k₂₂ lam γ M u' v' s) ξ|) := by linarith
      _ ≤ AQ * (CQ * (K * D + 0 + K * M * D * exp (-(εQ * X))) * weightQ lam γ ξ) :=
        mul_le_mul_of_nonneg_left h2 hAQ0
      _ = _ := by ring
  -- the map on pairs of bounded continuous functions
  have bnd : ∀ x : ℝ →ᵇ ℝ, ∀ s, |x s| ≤ ‖x‖ := fun x s => by
    have := x.norm_coe_le_norm s; rwa [Real.norm_eq_abs] at this
  have intQ : ∀ x : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ),
      IntegrableOn (fun s => exp (-(ρ * s)) * correctorRhsQ f₂ k₂₁ k₂₂ lam γ M x.1 x.2 s) (Ioi X) :=
    fun x => integrableOn_tail_iff.1
      (estQ x.1 x.2 x.1.continuous x.2.continuous _ _ (bnd x.1) (bnd x.2) X le_rfl).1
  have hcF : ∀ x : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ),
      Continuous (contractionP lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M x.1 x.2)) := fun x =>
    continuous_outP hX (continuous_correctorRhsP cf₁ c₁₁ c₁₂ x.1.continuous x.2.continuous)
  have hcG : ∀ x : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ),
      Continuous (contractionQ lam γ ρ d X M (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M x.1 x.2)) := fun x =>
    continuous_outQ hX hM
        (continuous_correctorRhsQ cf₂ c₂₁ c₂₂ x.1.continuous x.2.continuous) (intQ x)
  have hbF : ∀ x : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ), ∀ ξ,
      ‖contractionP lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M x.1 x.2) ξ‖ ≤
        AP * (CP * (K + (K * Cω * M * ‖x.2‖ + K * couplingConst θ * ‖x.1‖) * exp (-(εP * X)))) :=
    fun x ξ => by
      rw [Real.norm_eq_abs]
      exact abs_div_le_of (weightP_pos (le_trans hX (le_max_right ξ X)))
        (estP x.1 x.2 x.1.continuous x.2.continuous _ _ (bnd x.1) (bnd x.2) _
          (le_max_right ξ X))
  have hbG : ∀ x : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ), ∀ ξ,
      ‖contractionQ lam γ ρ d X M (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M x.1 x.2) ξ‖ ≤
        AQ * (CQ * (K * ‖x.1‖ + K + K * M * ‖x.2‖ * exp (-(εQ * X)))) / M :=
    fun x ξ => by
      rw [Real.norm_eq_abs]
      have hw := weightQ_pos (lam := lam) (γ := γ) (le_trans hX (le_max_right ξ X))
      refine abs_div_le_of (mul_pos hM hw) ?_
      have := (estQ x.1 x.2 x.1.continuous x.2.continuous _ _ (bnd x.1) (bnd x.2) _
        (le_max_right ξ X)).2
      calc _ ≤ _ := this
        _ = _ := by field_simp
  let Φ : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) → (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) := fun x =>
    (BoundedContinuousFunction.ofNormedAddCommGroup _ (hcF x) _ (hbF x),
      BoundedContinuousFunction.ofNormedAddCommGroup _ (hcG x) _ (hbG x))
  have hΦ1 : ∀ x ξ,
      (Φ x).1 ξ = contractionP lam Lam X (correctorRhsP f₁ k₁₁ k₁₂ lam γ M x.1 x.2) ξ :=
    fun _ _ => rfl
  have hΦ2 : ∀ x ξ,
      (Φ x).2 ξ = contractionQ lam γ ρ d X M (correctorRhsQ f₂ k₂₁ k₂₂ lam γ M x.1 x.2) ξ :=
    fun _ _ => rfl
  have hlip : ∀ x y, dist (Φ x) (Φ y) ≤ 1 / 2 * dist x y := by
    intro x y
    set D := dist x y
    have hD : 0 ≤ D := dist_nonneg
    have h1 : dist x.1 y.1 ≤ D := by simp only [D, Prod.dist_eq]; exact le_max_left _ _
    have h2 : dist x.2 y.2 ≤ D := by simp only [D, Prod.dist_eq]; exact le_max_right _ _
    have hu : ∀ s, |x.1 s - y.1 s| ≤ D := fun s => by
      rw [← Real.dist_eq]; exact (BoundedContinuousFunction.dist_coe_le_dist s).trans h1
    have hv : ∀ s, |x.2 s - y.2 s| ≤ D := fun s => by
      rw [← Real.dist_eq]; exact (BoundedContinuousFunction.dist_coe_le_dist s).trans h2
    rw [Prod.dist_eq]
    refine max_le ?_ ?_
    · refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun ξ => ?_
      rw [hΦ1, hΦ1, Real.dist_eq]
      unfold contractionP
      have hξc : X ≤ max ξ X := le_max_right _ _
      have hw := weightP_pos (lam := lam) (le_trans hX hξc)
      rw [← sub_div]
      refine abs_div_le_of hw ?_
      have := lipP x.1 x.2 y.1 y.2 x.1.continuous x.2.continuous y.1.continuous
        y.2.continuous D hu hv _ hξc
      calc _ ≤ _ := this
        _ ≤ 1 / 2 * D * weightP lam (max ξ X) := by
          have h5 := (weightP_pos (lam := lam) (le_trans hX hξc)).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsm1 hD) h5
    · refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun ξ => ?_
      rw [hΦ2, hΦ2, Real.dist_eq]
      unfold contractionQ
      have hξc : X ≤ max ξ X := le_max_right _ _
      have hw := weightQ_pos (lam := lam) (γ := γ) (le_trans hX hξc)
      rw [← sub_div]
      refine abs_div_le_of (mul_pos hM hw) ?_
      have := lipQ x.1 x.2 y.1 y.2 x.1.continuous x.2.continuous y.1.continuous
        y.2.continuous _ _ _ _ (bnd x.1) (bnd x.2) (bnd y.1) (bnd y.2) D hu hv _ hξc
      have hE := (exp_pos (-(εQ * X))).le
      have e : AQ * (CQ * (K * D + 0 + K * M * D * exp (-(εQ * X)))) * weightQ lam γ (max ξ X) =
          (AQ * CQ * K / M + AQ * CQ * K * exp (-(εQ * X))) * D *
            (M * weightQ lam γ (max ξ X)) := by
        field_simp
        ring
      calc _ ≤ _ := this
        _ = _ := e
        _ ≤ (1 / 4 + 1 / 4) * D * (M * weightQ lam γ (max ξ X)) := by
          have h4 : AQ * CQ * K / M + AQ * CQ * K * exp (-(εQ * X)) ≤ 1 / 4 + 1 / 4 := by
            linarith
          have h5 : 0 ≤ M * weightQ lam γ (max ξ X) := (mul_pos hM hw).le
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h4 hD) h5
        _ = _ := by ring
  have hK2 : ((1 / 2 : NNReal) : ℝ) = 1 / 2 := by norm_num
  have hlt : (1 / 2 : NNReal) < 1 := by rw [← NNReal.coe_lt_coe, hK2]; norm_num
  have hcon : ContractingWith (1 / 2 : NNReal) Φ :=
    ⟨hlt, LipschitzWith.of_dist_le_mul fun x y => by rw [hK2]; exact hlip x y⟩
  set x := ContractingWith.fixedPoint Φ hcon
  have hfix : Φ x = x := ContractingWith.fixedPoint_isFixedPt (f := Φ) (hf := hcon)
  refine ⟨x.1, x.2, x.1.continuous, x.2.continuous, ⟨_, bnd x.1⟩, ⟨_, bnd x.2⟩,
    fun ξ hξ => ⟨?_, ?_⟩⟩
  · have e := congrArg (fun z : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) => z.1 ξ) hfix
    simp only [hΦ1] at e
    unfold contractionP at e
    rw [max_eq_left hξ] at e
    have hw := weightP_pos (lam := lam) (le_trans hX hξ)
    rw [← e]; field_simp
  · have e := congrArg (fun z : (ℝ →ᵇ ℝ) × (ℝ →ᵇ ℝ) => z.2 ξ) hfix
    simp only [hΦ2] at e
    unfold contractionQ at e
    rw [max_eq_left hξ] at e
    have hw := weightQ_pos (lam := lam) (γ := γ) (le_trans hX hξ)
    rw [← e]; field_simp

end ReactionDiffusionLib.LV
