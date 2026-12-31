/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Large.CoerId
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeLarge
import ReactionDiffusionLib.LamLou.Internal.Ch02Large.TimeWeight
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem2210Aux

/-!
# Coercivity of the adjoint for large diffusion (internal)

Lam–Lou, Remark 2.2.12 (p. 45); the coercivity lower bound. If the
continuous periodic potential `c` depends on `x`, i.e. `Q = ∫∫ (c − c̄)² > 0` with
`c̄(t) = ⨍_Ω c(·, t)`, then there are `κ > 0` and `D` such that for `d ≥ D` every positive adjoint
eigenfunction `ψ` (`−ψ_t − d Δψ − c ψ = ℓ ψ`, `|ℓ| ≤ M`) satisfies
`κ b(0) ≤ d ‖∇ψ‖`, `b = ⨍_Ω ψ` (`coercive`).

Proof: `coer_identity` with a smooth periodic `g` close to `c`; the left side is at least
`(b(0)/e^{2M}) Q − 2 M δ e^{2M} b(0) |Ω × (0, 1)|` (`main_lower`), the terms with `ψ* = ψ − b` are
`O(b(0)/d)` (`Energy.dev_bound` for the reflected adjoint), and the gradient term is at most
`N B₂ |Ω × (0, 1)|^{1/2} d ‖∇ψ‖` (`abs_integral_grad_le`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.main_lower`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Large.coercive`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Large

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- `|∫∫ w f| ≤ B |Ω × (0, 1)|^{1/2} ‖f‖` for a continuous weight with `|w| ≤ B`. -/
theorem abs_integral_mul_le_sqrt {Ω : Set E} (hΩo : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {w f : E × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (hwc : ContinuousOn w (closure Ω ×ˢ Icc 0 1))
    (hw : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |w X| ≤ B)
    (hf : MemLp f 2 (volume.restrict (Ω ×ˢ Ioo 0 1))) :
    |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, w X * f X| ≤
      B * √(volume.real (Ω ×ˢ Ioo (0 : ℝ) 1)) * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X ^ 2) := by
  have : IsFiniteMeasure (volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)) :=
    isFiniteMeasure_restrict.2 ((hΩb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top).ne
  have h := abs_integral_weight_mul_le hΩo hΩb hB hwc hw (memLp_const (1 : ℝ)) hf
  have e : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (1 : ℝ) ^ 2 = volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    simp
  simp only [mul_one] at h
  rw [e] at h
  exact h

variable {Ω : Set E} {O : Opens (E × ℝ)} {ψ : E × ℝ → ℝ} {Dψ : E × ℝ → E →L[ℝ] ℝ}
  {ψxx : Fin N → Fin N → E × ℝ → ℝ} {ψt : E × ℝ → ℝ}

/-- `|∫∫ ∇g · ∇ψ| ≤ N B₂ |Ω × (0, 1)|^{1/2} ‖∇ψ‖` for `‖∇_x g‖ ≤ B₂`. -/
theorem abs_integral_grad_le (hψ : PerData Ω O ψ Dψ ψxx ψt) {g : E × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) {B₂ : ℝ} (hB₂ : 0 ≤ B₂)
    (hgb : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, ‖sgrad g X‖ ≤ B₂) :
    |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
        ∑ i, sgrad g X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)| ≤
      N * (B₂ * √(volume.real (Ω ×ˢ Ioo (0 : ℝ) 1)) *
        √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2)) := by
  have hΩb := hψ.bdd
  have hsc : ∀ i : Fin N, ContinuousOn (fun X => sgrad g X (EuclideanSpace.single i 1))
      (closure Ω ×ˢ Icc 0 1) := fun i =>
    (continuous_sgrad hg).continuousOn.clm_apply continuousOn_const
  have hi : ∀ i : Fin N, IntegrableOn
      (fun X => sgrad g X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := fun i =>
    integrableOn_cyl_of_continuousOn hΩb ((hsc i).mul (hψ.contDi i))
  have hSc : ContinuousOn (fun X => ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2)
      (closure Ω ×ˢ Icc 0 1) := continuousOn_finsetSum _ fun i _ => (hψ.contDi i).pow 2
  have hone : ∀ i : Fin N, |∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
      sgrad g X (EuclideanSpace.single i 1) * Dψ X (EuclideanSpace.single i 1)| ≤
      B₂ * √(volume.real (Ω ×ˢ Ioo (0 : ℝ) 1)) *
        √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) := by
    intro i
    refine (abs_integral_mul_le_sqrt hψ.isOpen hΩb hB₂ (hsc i) (fun X hX => ?_)
      (memLp_two_of_contOn hψ (hψ.contDi i))).trans ?_
    · rw [← Real.norm_eq_abs]
      refine ((sgrad g X).le_opNorm _).trans ?_
      rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin N)).1 i, mul_one]
      exact hgb X hX
    · refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)
      refine setIntegral_mono_on
        (integrableOn_cyl_of_continuousOn hΩb ((hψ.contDi i).pow 2))
        (integrableOn_cyl_of_continuousOn hΩb hSc) hψ.measurableSet fun X _ => ?_
      exact Finset.single_le_sum (f := fun j => (Dψ X (EuclideanSpace.single j 1)) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [integral_finsetSum _ fun i _ => hi i]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hone i).trans ?_
  simp

/-- **The main term from below**: for `|c| ≤ M`, `|c − g| ≤ δ` and `b(0) ≤ e₂ b(t)`,
`b(t) ≤ e₂ b(0)`: `(b(0)/e₂) Q − 2 M δ e₂ b(0) |Ω × (0, 1)| ≤ ∫∫ c (g − ḡ) b`. -/
theorem main_lower (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {M : ℝ}
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) {g : E × ℝ → ℝ}
    (hgc : ContinuousOn g (closure Ω ×ˢ Icc 0 1)) {δ : ℝ}
    (hδ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X - g X| ≤ δ) {e₂ b₀ : ℝ} (he₂ : 0 < e₂)
    (hlo : ∀ t ∈ Icc (0 : ℝ) 1, b₀ ≤ e₂ * savg Ω ψ t)
    (hhi : ∀ t ∈ Icc (0 : ℝ) 1, savg Ω ψ t ≤ e₂ * b₀) :
    b₀ / e₂ * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2) -
        2 * M * δ * (e₂ * b₀) * volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) ≤
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (g X - savg Ω g X.2) * savg Ω ψ X.2 := by
  have hΩb := hψ.bdd
  have hcyl := hψ.measurableSet
  have hfin : volume (Ω ×ˢ Ioo (0 : ℝ) 1) < ⊤ :=
    (hΩb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top
  have hbc' := continuousOn_savg' hψ
  have hcbc : ContinuousOn (fun X : E × ℝ => savg Ω c X.2) (closure Ω ×ˢ Icc 0 1) :=
    PerData.continuousOn_tweight (Ω := Ω) (continuousOn_savg hψ.isOpen hΩb hcc)
  have hgbc : ContinuousOn (fun X : E × ℝ => savg Ω g X.2) (closure Ω ×ˢ Icc 0 1) :=
    PerData.continuousOn_tweight (Ω := Ω) (continuousOn_savg hψ.isOpen hΩb hgc)
  have ic : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      IntegrableOn f (Ω ×ˢ Ioo (0 : ℝ) 1) := fun hf => integrableOn_cyl_of_continuousOn hΩb hf
  -- `∫∫ c (c − c̄) b = ∫∫ (c − c̄)² b`
  have h0 := integral_tweight_dev hΩ hcc (w := fun t => savg Ω c t * savg Ω ψ t)
    ((continuousOn_savg hψ.isOpen hΩb hcc).mul (continuousOn_savg hψ.isOpen hΩb hψ.cont))
  have m1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (c X - savg Ω c X.2) * savg Ω ψ X.2 =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2 * savg Ω ψ X.2 := by
    have i1 : IntegrableOn (fun X => (c X - savg Ω c X.2) ^ 2 * savg Ω ψ X.2)
        (Ω ×ˢ Ioo (0 : ℝ) 1) := ic (((hcc.sub hcbc).pow 2).mul hbc')
    have i2 : IntegrableOn (fun X => savg Ω c X.2 * savg Ω ψ X.2 * (c X - savg Ω c X.2))
        (Ω ×ˢ Ioo (0 : ℝ) 1) := ic ((hcbc.mul hbc').mul (hcc.sub hcbc))
    have e : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (c X - savg Ω c X.2) * savg Ω ψ X.2 =
        (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2 * savg Ω ψ X.2) +
          ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, savg Ω c X.2 * savg Ω ψ X.2 * (c X - savg Ω c X.2) := by
      rw [← integral_add i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun X => by ring)
    rw [e, h0, add_zero]
  -- `∫∫ (c − c̄)² b ≥ (b₀/e₂) Q`
  have m2 : b₀ / e₂ * (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2) ≤
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2 * savg Ω ψ X.2 := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (ic (continuousOn_const.mul ((hcc.sub hcbc).pow 2)))
      (ic (((hcc.sub hcbc).pow 2).mul hbc')) hcyl fun X hX => ?_
    have hX2 : X.2 ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hX.2
    have h1 : b₀ / e₂ ≤ savg Ω ψ X.2 := by rw [div_le_iff₀ he₂]; linarith [hlo X.2 hX2]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  -- `|∫∫ c (g − ḡ) b − ∫∫ c (c − c̄) b| ≤ 2 M δ e₂ b₀ |Ω × (0, 1)|`
  have m3 : |(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (g X - savg Ω g X.2) * savg Ω ψ X.2) -
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, c X * (c X - savg Ω c X.2) * savg Ω ψ X.2| ≤
      2 * M * δ * (e₂ * b₀) * volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) := by
    have j1 : IntegrableOn (fun X => c X * (g X - savg Ω g X.2) * savg Ω ψ X.2)
        (Ω ×ˢ Ioo (0 : ℝ) 1) := ic ((hcc.mul (hgc.sub hgbc)).mul hbc')
    have j2 : IntegrableOn (fun X => c X * (c X - savg Ω c X.2) * savg Ω ψ X.2)
        (Ω ×ˢ Ioo (0 : ℝ) 1) := ic ((hcc.mul (hcc.sub hcbc)).mul hbc')
    rw [← integral_sub j1 j2, ← Real.norm_eq_abs]
    refine norm_setIntegral_le_of_norm_le_const hfin fun X hX => ?_
    have hX' : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    have hX2 : X.2 ∈ Icc (0 : ℝ) 1 := hX'.2
    have hb0 := savg_pos hΩ hψ hpos hX2
    have hgb := abs_savg_sub_le hΩ hgc hcc
      (fun Y hY => by rw [abs_sub_comm]; exact hδ Y hY) hX2
    have hcg := hδ X hX'
    have e : c X * (g X - savg Ω g X.2) * savg Ω ψ X.2 -
        c X * (c X - savg Ω c X.2) * savg Ω ψ X.2 =
        c X * (-(c X - g X) - (savg Ω g X.2 - savg Ω c X.2)) * savg Ω ψ X.2 := by ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hb0]
    have h1 : |-(c X - g X) - (savg Ω g X.2 - savg Ω c X.2)| ≤ 2 * δ := by
      refine (abs_sub _ _).trans ?_
      rw [abs_neg]
      linarith
    have hδ0 : 0 ≤ δ := (abs_nonneg _).trans hcg
    calc |c X| * |-(c X - g X) - (savg Ω g X.2 - savg Ω c X.2)| * savg Ω ψ X.2 ≤
        M * (2 * δ) * (e₂ * b₀) := by
          have hM' := hM X hX'
          have hM0 : 0 ≤ M := (abs_nonneg _).trans hM'
          exact mul_le_mul (mul_le_mul hM' h1 (abs_nonneg _) hM0) (hhi X.2 hX2) hb0.le
            (mul_nonneg hM0 (by linarith))
      _ = 2 * M * δ * (e₂ * b₀) := by ring
  rw [m1] at m3
  rw [abs_le] at m3
  linarith

/-- **One step of the coercivity estimate**, at a fixed large `d`, for a fixed smooth `g` near
`c` (constants `V = |Ω × (0, 1)|`, `Q = ∫∫ (c − c̄)²`, `e₂ = e^{2M}`):
`b(0) Q / (2 e₂) ≤ d N B₂ √V ‖∇ψ‖`. -/
theorem coercive_at (hΩ : IsSmoothConnectedDomain Ω) (hψ : PerData Ω O ψ Dψ ψxx ψt)
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) {d ℓ : ℝ}
    (heq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) {M : ℝ}
    (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M) (hℓ : |ℓ| ≤ M) (hM0 : 0 ≤ M) {CP : ℝ}
    (hCP0 : 0 ≤ CP)
    (hCP : ∀ (f : E → ℝ) (Df : E → E →L[ℝ] ℝ), ContinuousOn f (closure Ω) →
      ContinuousOn Df (closure Ω) → (∀ x ∈ Ω, HasFDerivAt f (Df x) x) →
      ∫ x in Ω, (f x - ⨍ y in Ω, f y) ^ 2 ≤
        CP * ∫ x in Ω, ∑ i, (Df x (EuclideanSpace.single i 1)) ^ 2)
    {V Q : ℝ} (hV : volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) = V) (hV0 : 0 < V)
    (hQ : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2 = Q) (hQ0 : 0 < Q)
    {g : E × ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hg01 : ∀ x, g (x, 0) = g (x, 1)) {δ B₀ B₁ B₂ : ℝ}
    (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hgδ : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |c X - g X| ≤ δ)
    (hg0 : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |g X| ≤ B₀)
    (hg1 : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |tder g X| ≤ B₁)
    (hg2 : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, ‖sgrad g X‖ ≤ B₂)
    (ht1 : 2 * M * δ * Real.exp (2 * M) * V ≤ Q / Real.exp (2 * M) / 4)
    (hd : 0 < d) (hdM : 16 * M ^ 2 * CP ^ 2 ≤ d ^ 2)
    (hdQ : 4 * Real.exp (2 * M) * (B₁ + 2 * M * (2 * B₀)) *
      (4 * M * CP * Real.exp (2 * M) * V) ≤ d * Q) :
    savg Ω ψ 0 / Real.exp (2 * M) * Q / 2 ≤
      d * (N * (B₂ * √V *
        √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2))) := by
  have hΩb := hΩ.isBounded
  have he₂ : 0 < Real.exp (2 * M) := Real.exp_pos _
  have hgcont : ContinuousOn g (closure Ω ×ˢ Icc 0 1) := hg.continuous.continuousOn
  have hI0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hb₀ : 0 < savg Ω ψ 0 := savg_pos hΩ hψ hpos hI0
  have hmain := main_lower hΩ hψ hpos hcc hM hgcont hgδ he₂
    (fun t ht => adj_savg_le_exp_mul hΩ hψ hpos hcc heq hM hℓ ht hI0)
    (fun t ht => adj_savg_le_exp_mul hΩ hψ hpos hcc heq hM hℓ hI0 ht)
  rw [coer_identity hΩ hψ hpos hcc heq hg hg01, hV, hQ] at hmain
  -- the size of `ψ* = ψ − b`
  have hP := adj_dev_bound hΩ hψ hpos hcc heq hM hℓ hCP0 hCP
  have hS := adj_integral_sq_le_savg hΩ hψ hpos hcc heq hM hℓ hCP0 hCP hd hdM hI0
  have he4 : Real.exp (4 * M) = Real.exp (2 * M) ^ 2 := by
    rw [sq, ← Real.exp_add]; ring_nf
  rw [he4, hV] at hS
  set R := 4 * M * CP * Real.exp (2 * M) * savg Ω ψ 0 / d with hRdef
  have hR0 : 0 ≤ R := by positivity
  have hPR : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) ^ 2 ≤ R ^ 2 * V := by
    have h1 : d ^ 2 * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) ^ 2 ≤
        d ^ 2 * (R ^ 2 * V) := by
      have e : d ^ 2 * (R ^ 2 * V) = 4 * M ^ 2 * CP ^ 2 *
          (4 * Real.exp (2 * M) ^ 2 * savg Ω ψ 0 ^ 2 * V) := by
        rw [hRdef]; field_simp
      rw [e]
      exact hP.trans (mul_le_mul_of_nonneg_left hS (by positivity))
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hsP : √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) ^ 2) ≤ R * √V := by
    have := Real.sqrt_le_sqrt hPR
    rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hR0] at this
  -- the three error terms
  have hψsc := continuousOn_dev hψ.isOpen hΩb hψ.cont
  have hgbc : ContinuousOn (fun X : E × ℝ => savg Ω g X.2) (closure Ω ×ˢ Icc 0 1) :=
    PerData.continuousOn_tweight (Ω := Ω) (continuousOn_savg hψ.isOpen hΩb hgcont)
  have he1 := abs_integral_mul_le_sqrt hψ.isOpen hΩb hB₁ (continuous_tder hg).continuousOn hg1
    (memLp_two_of_contOn hψ hψsc)
  have hgb : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, |(c X + ℓ) * (g X - savg Ω g X.2)| ≤
      2 * M * (2 * B₀) := by
    intro X hX
    have h0 : |savg Ω g X.2| ≤ B₀ := by
      have h1 := abs_savg_sub_le hΩ hgcont (continuousOn_const (c := (0 : ℝ))) (δ := B₀)
        (fun Y hY => by rw [sub_zero]; exact hg0 Y hY) hX.2
      simpa [savg] using h1
    rw [abs_mul]
    refine mul_le_mul ((abs_add_le _ _).trans (by linarith [hM X hX])) ?_ (abs_nonneg _)
      (by positivity)
    refine (abs_sub _ _).trans ?_
    linarith [hg0 X hX]
  have he2 := abs_integral_mul_le_sqrt hψ.isOpen hΩb (by positivity)
    (w := fun X => (c X + ℓ) * (g X - savg Ω g X.2))
    ((hcc.add continuousOn_const).mul (hgcont.sub hgbc)) hgb (memLp_two_of_contOn hψ hψsc)
  beta_reduce at he2
  have he3 := abs_integral_grad_le hψ hg hB₂ hg2
  rw [hV] at he1 he2 he3
  have hsV : √V * √V = V := Real.mul_self_sqrt hV0.le
  -- the algebra
  have t1 : 2 * M * δ * (Real.exp (2 * M) * savg Ω ψ 0) * V ≤
      savg Ω ψ 0 / Real.exp (2 * M) * Q / 4 := by
    have := mul_le_mul_of_nonneg_left ht1 hb₀.le
    calc _ = savg Ω ψ 0 * (2 * M * δ * Real.exp (2 * M) * V) := by ring
      _ ≤ savg Ω ψ 0 * (Q / Real.exp (2 * M) / 4) := this
      _ = _ := by ring
  have t2 : (B₁ + 2 * M * (2 * B₀)) * √V *
      √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (ψ X - savg Ω ψ X.2) ^ 2) ≤
      savg Ω ψ 0 / Real.exp (2 * M) * Q / 4 := by
    refine (mul_le_mul_of_nonneg_left hsP (by positivity)).trans ?_
    have e1 : (B₁ + 2 * M * (2 * B₀)) * √V * (R * √V) =
        4 * Real.exp (2 * M) * (B₁ + 2 * M * (2 * B₀)) * (4 * M * CP * Real.exp (2 * M) * V) *
          savg Ω ψ 0 / (4 * Real.exp (2 * M) * d) := by
      rw [show (B₁ + 2 * M * (2 * B₀)) * √V * (R * √V) =
        (B₁ + 2 * M * (2 * B₀)) * R * (√V * √V) by ring, hsV, hRdef]
      field_simp
    have e2 : savg Ω ψ 0 / Real.exp (2 * M) * Q / 4 =
        d * Q * savg Ω ψ 0 / (4 * Real.exp (2 * M) * d) := by
      field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hdQ hb₀.le) (by positivity)
  rw [abs_le] at he1 he2 he3
  have h3 := mul_le_mul_of_nonneg_left he3.2 hd.le
  nlinarith

/-- **Coercivity of the adjoint for large diffusion**: if
`Q = ∫∫ (c − c̄)² > 0`, there are `κ > 0` and `D > 0` such that `κ b(0) ≤ d ‖∇ψ‖` for `d ≥ D`
and every positive adjoint eigenfunction `ψ` with `|ℓ| ≤ M`. -/
theorem coercive (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1)) (hc01 : ∀ x ∈ closure Ω, c (x, 0) = c (x, 1))
    {M : ℝ} (hM : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X| ≤ M)
    (hQ : 0 < ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ D : ℝ, 0 < D ∧ ∀ d : ℝ, D ≤ d → ∀ (O : Opens (E × ℝ))
      (ψ : E × ℝ → ℝ) (Dψ : E × ℝ → E →L[ℝ] ℝ) (ψxx : Fin N → Fin N → E × ℝ → ℝ)
      (ψt : E × ℝ → ℝ) (ℓ : ℝ), PerData Ω O ψ Dψ ψxx ψt →
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) → |ℓ| ≤ M →
      (∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = ℓ * ψ X) →
      κ * savg Ω ψ 0 ≤
        d * √(∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2) := by
  have hΩb := hΩ.isBounded
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩb.isCompact_closure.prod isCompact_Icc
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hM0 : 0 ≤ M :=
    (abs_nonneg _).trans (hM (x₀, 0) ⟨subset_closure hx₀, left_mem_Icc.2 zero_le_one⟩)
  obtain ⟨CP, hCP0, hCP⟩ := exists_poincare_C1 hΩ
  obtain ⟨V, hV⟩ : ∃ V, volume.real (Ω ×ˢ Ioo (0 : ℝ) 1) = V := ⟨_, rfl⟩
  have hV0 : 0 < V := by
    have hne : (Ω ×ˢ Ioo (0 : ℝ) 1).Nonempty := ⟨(x₀, 1 / 2), hx₀, by norm_num, by norm_num⟩
    rw [← hV]
    exact ENNReal.toReal_pos ((hΩ.isOpen.prod isOpen_Ioo).measure_ne_zero volume hne)
      (hΩb.prod (Metric.isBounded_Ioo (0 : ℝ) 1)).measure_lt_top.ne
  obtain ⟨Q, hQe⟩ : ∃ Q, ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c X - savg Ω c X.2) ^ 2 = Q := ⟨_, rfl⟩
  rw [hQe] at hQ
  obtain ⟨e₂, he₂def⟩ : ∃ e, Real.exp (2 * M) = e := ⟨_, rfl⟩
  have he₂ : 0 < e₂ := he₂def ▸ Real.exp_pos _
  obtain ⟨δ, hδdef⟩ : ∃ δ, Q / (8 * (M + 1) * V * e₂ ^ 2) = δ := ⟨_, rfl⟩
  have hδ0 : 0 < δ := hδdef ▸ by positivity
  obtain ⟨g, hg, hg01, hgc⟩ := exists_periodic_near hΩb hcc hc01 (δ := δ / 3) (by positivity)
  have hgδ : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |c X - g X| ≤ δ := fun X hX => by
    have := hgc X hX; linarith
  obtain ⟨C₀, hC₀⟩ := hK.exists_bound_of_continuousOn hg.continuous.continuousOn
  obtain ⟨C₁, hC₁⟩ := hK.exists_bound_of_continuousOn (continuous_tder hg).continuousOn
  obtain ⟨C₂, hC₂⟩ := hK.exists_bound_of_continuousOn (continuous_sgrad hg).continuousOn
  have hg0 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |g X| ≤ max C₀ 0 := fun X hX =>
    ((Real.norm_eq_abs _).symm.le.trans (hC₀ X hX)).trans (le_max_left _ _)
  have hg1 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, |tder g X| ≤ max C₁ 0 := fun X hX =>
    ((Real.norm_eq_abs _).symm.le.trans (hC₁ X hX)).trans (le_max_left _ _)
  have hg2 : ∀ X ∈ closure Ω ×ˢ Icc 0 1, ‖sgrad g X‖ ≤ max C₂ 0 := fun X hX =>
    (hC₂ X hX).trans (le_max_left _ _)
  obtain ⟨B₀, hB₀e⟩ : ∃ B, max C₀ 0 = B := ⟨_, rfl⟩
  obtain ⟨B₁, hB₁e⟩ : ∃ B, max C₁ 0 = B := ⟨_, rfl⟩
  obtain ⟨B₂, hB₂e⟩ : ∃ B, max C₂ 0 = B := ⟨_, rfl⟩
  have hB₀ : 0 ≤ B₀ := hB₀e ▸ le_max_right _ _
  have hB₁ : 0 ≤ B₁ := hB₁e ▸ le_max_right _ _
  have hB₂ : 0 ≤ B₂ := hB₂e ▸ le_max_right _ _
  rw [hB₀e] at hg0
  rw [hB₁e] at hg1
  rw [hB₂e] at hg2
  obtain ⟨K, hKe⟩ : ∃ K, 4 * e₂ * (B₁ + 2 * M * (2 * B₀)) * (4 * M * CP * e₂ * V) = K :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKe ▸ by positivity
  have ht1 : 2 * M * δ * e₂ * V ≤ Q / e₂ / 4 := by
    have e : 2 * M * δ * e₂ * V = M / (M + 1) * (Q / e₂ / 4) := by
      rw [← hδdef]; field_simp; ring
    rw [e]
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [div_le_one (by linarith)]; linarith
  refine ⟨Q / (2 * e₂ * (N * B₂ * √V + 1)), by positivity, 4 * M * CP + K / Q + 1,
    by positivity, fun d hdD O ψ Dψ ψxx ψt ℓ hψ hpos hℓ heq => ?_⟩
  have h0 : 0 ≤ 4 * M * CP := by positivity
  have hq0 : 0 ≤ K / Q := by positivity
  have hd : 0 < d := by linarith
  have hdM : 16 * M ^ 2 * CP ^ 2 ≤ d ^ 2 := by nlinarith
  have hdQ : K ≤ d * Q := by
    have h1 : K / Q ≤ d := by linarith
    rwa [div_le_iff₀ hQ] at h1
  rw [← he₂def] at ht1 hKe
  rw [← hKe] at hdQ
  have hstep := coercive_at hΩ hψ hpos hcc heq hM hℓ hM0 hCP0 hCP hV hV0 hQe hQ hg hg01 hB₀ hB₁
    hB₂ hgδ hg0 hg1 hg2 ht1 hd hdM hdQ
  rw [he₂def] at hstep
  have hsG := Real.sqrt_nonneg
    (∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, ∑ i, (Dψ X (EuclideanSpace.single i 1)) ^ 2)
  have e : Q / (2 * e₂ * (N * B₂ * √V + 1)) * savg Ω ψ 0 =
      savg Ω ψ 0 / e₂ * Q / 2 / (N * B₂ * √V + 1) := by
    field_simp
  rw [e, div_le_iff₀ (by positivity)]
  have h2 := mul_nonneg hd.le hsG
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Large

end
