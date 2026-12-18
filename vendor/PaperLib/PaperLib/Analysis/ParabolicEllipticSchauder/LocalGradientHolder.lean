module

public import PaperLib.Analysis.ParabolicEllipticSchauder.VerticalAntiderivative

import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.PDE.Regularity.DivergenceFormSchauder
import TauCeti.Analysis.PDE.Regularity.Inhomogeneous
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Analysis.Sobolev.W1p.Restriction
import TauCeti.Analysis.Sobolev.WeakDeriv.ContinuousRepresentative

/-!
# Local $C^{1,\theta}$ Regularity via De Giorgi and Divergence-Form Schauder

This module establishes local $C^{1,\theta}$ regularity and uniform linear gradient estimates for
$H^1$ weak solutions of divergence-form elliptic equations
$$-\mathrm{div}(a \nabla u) + c u = f_0$$
on a Euclidean ball $B(x_0, r_2) \subset \mathbb{R}^{m+1}$ with uniformly elliptic $\theta$-Hölder
principal matrix $a$ and bounded $\theta$-Hölder coefficients $c, f_0$.

The proof runs a three-stage concentric-ball bootstrap:
1. **De Giorgi regularity**: `exists_holderOnWith_preciseRepresentative_of_memLp` produces an
   exponent $\beta \in (0, 1]$ such that the precise representative of $u$ is $\beta$-Hölder on
   $\overline{B(x_0, \frac{7}{8} r_2)}$ with constant controlled linearly by $M_u + M_f$.
2. **Intermediate divergence-form Schauder**: rewriting $f_0 - c u$ as $-\mathrm{div}\, G_1$ via
   `verticalAntiderivative` and applying
   `exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm` at
   exponent $\alpha_1 = \min(\theta, \beta)$ yields a $C^1$ representative $u_{\mathrm{rep}}$ on
   $B(x_0, \frac{3}{4} r_2)$ with linearly controlled gradient bound, hence Lipschitz (and
   $\theta$-Hölder) on $B(x_0, \frac{3}{4} r_2)$.
3. **Full-exponent divergence-form Schauder**: a second vertical antiderivative and
   divergence-form Schauder pass at the full exponent $\theta$ gives a $\theta$-Hölder bound on
   $D u_{\mathrm{rep}}$ on $B(x_0, r_2 / 2)$ controlled linearly by
   $\|u\|_{H^1} + M_u + M_f + K_f$.

For even reflected weak solutions around $x_0 = 0$, the module also proves that the $C^1$
representative is pointwise even and has vanishing normal derivative on $\{y_m = 0\}$.

## Main declarations

* `TauCeti.PDE.exists_c1Holder_representative_of_weakPDE`: uniform local $C^{1,\theta}$
  regularity on $B(x_0, r_2 / 2)$ for divergence-form weak solutions on $B(x_0, r_2)$.
* `TauCeti.PDE.even_and_normalDeriv_zero_of_ae_even`: pointwise evenness and vanishing vertical
  derivative on $\{y_m = 0\}$ for $C^1$ representatives of a.e.-even functions.
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter Topology TopologicalSpace TauCeti.MeasureTheory
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal

namespace TauCeti.PDE

/-! ### Three-Stage Concentric-Ball $C^{1,\theta}$ Bootstrap -/

section C1HolderBootstrap

private lemma uniformlyEllipticOn_mono {m : ℕ} {S T : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {lam_a Lam_a : ℝ} (h : UniformlyEllipticOn T a lam_a Lam_a) (hsub : S ⊆ T) :
    UniformlyEllipticOn S a lam_a Lam_a :=
  uniformlyEllipticOn_iff.mpr
    ⟨h.pos, h.le, fun _ hx ↦ (uniformlyEllipticOn_iff.mp h).2.2 (hsub hx)⟩

/-- Stage 1 (De Giorgi): produces an exponent `β ∈ (0, 1]` and a linear `β`-Hölder bound on the
precise representative `u_p` on `closedBall x₀ (7 / 8 * r₂)`. -/
private lemma stage1_degiorgi_holder {m : ℕ} {θ lam_a Lam_a r₂ : ℝ}
    (hθ0 : 0 < θ) (hr₂ : 0 < r₂)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {Ka : ℝ≥0}
    (ha_ell : UniformlyEllipticOn (ball x₀ r₂) a lam_a Lam_a)
    (ha_hold : HolderOnWith Ka θ.toNNReal (fun y ↦ matrixBilinearForm (a y)) (ball x₀ r₂))
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_c : ℝ} {Kc : ℝ≥0}
    (hMc : 0 ≤ M_c) (hc_bd : ∀ y ∈ ball x₀ r₂, |c y| ≤ M_c)
    (hc_hold : HolderOnWith Kc θ.toNNReal c (ball x₀ r₂)) :
    ∃ (β : ℝ≥0) (C₁ : ℝ), 0 < β ∧ β ≤ 1 ∧ 0 ≤ C₁ ∧
      ∀ {f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_f M_u : ℝ} {Kf : ℝ≥0}
        {u : W1p volume ⟨ball x₀ r₂, isOpen_ball⟩ 2},
        0 ≤ M_f → 0 ≤ M_u →
        (∀ y ∈ ball x₀ r₂, |f₀ y| ≤ M_f) →
        HolderOnWith Kf θ.toNNReal f₀ (ball x₀ r₂) →
        (∀ᵐ y ∂volume.restrict (ball x₀ r₂), |W1p.value u y| ≤ M_u) →
        (∀ φ : 𝓓(⟨ball x₀ r₂, isOpen_ball⟩, ℝ),
          energyFormH1 a 0 0 u
            (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₂, isOpen_ball⟩ 2 φ) =
          ∫ y in ball x₀ r₂,
            (f₀ y - c y * W1p.value u y) *
              (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) →
        HolderOnWith (C₁ * (M_u + M_f)).toNNReal β
          (preciseRepresentative volume (W1p.value u))
          (closedBall x₀ (7 / 8 * r₂)) ∧
        (∀ y ∈ closedBall x₀ (7 / 8 * r₂),
          |preciseRepresentative volume (W1p.value u) y| ≤ M_u) := by
  let r_exp : ℝ≥0 := (m + 2 : ℕ)
  have hr1 : (1 : ℝ≥0) < r_exp := by
    change (1 : ℝ≥0) < (m + 2 : ℕ)
    exact_mod_cast (show 1 < m + 2 by omega)
  have hrn : (Fintype.card (Fin (m + 1)) : ℝ) < 2 * (r_exp : ℝ) := by
    simp only [Fintype.card_fin, r_exp, NNReal.coe_natCast]
    push_cast
    linarith
  obtain ⟨β, C_dg, hβ0, hβ1, hCdg_pos, hdg⟩ :=
    exists_holderOnWith_preciseRepresentative_of_memLp (mu := volume) (ι := Fin (m + 1))
      (lam := lam_a) (Lam := Lam_a) hr1 hrn
  have hθ_pos_nn : (0 : ℝ≥0) < θ.toNNReal := Real.toNNReal_pos.mpr hθ0
  have ha_cont : ContinuousOn a (ball x₀ r₂) :=
    continuousOn_of_continuousOn_matrixBilinearForm (ha_hold.continuousOn hθ_pos_nn)
  have ha_aesm : AEStronglyMeasurable a (volume.restrict (ball x₀ r₂)) :=
    ContinuousOn.aestronglyMeasurable (β := Fin (m + 1) → Fin (m + 1) → ℝ)
      ha_cont measurableSet_ball
  have hc_aesm : AEStronglyMeasurable c (volume.restrict (ball x₀ r₂)) :=
    (hc_hold.continuousOn hθ_pos_nn).aestronglyMeasurable measurableSet_ball
  let R₁ : ℝ := r₂ / 16
  have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
  have hR₁_sub : cthickening R₁ (closedBall x₀ (7 / 8 * r₂)) ⊆ ball x₀ r₂ :=
    cthickening_closedBall_subset_ball hR₁_pos.le (by dsimp only [R₁]; linarith)
  let V₂ : ℝ := volume.real (ball x₀ r₂)
  have hV₂_nn : 0 ≤ V₂ := ENNReal.toReal_nonneg
  have hfin₂ : volume (ball x₀ r₂) < ⊤ := measure_ball_lt_top
  let A_u : ℝ := C_dg * R₁ ^ (-(β : ℝ)) *
    (R₁ ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) * √V₂ +
      R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
        (V₂ ^ ((r_exp : ℝ)⁻¹) * M_c) / lam_a)
  let A_f : ℝ := C_dg * R₁ ^ (-(β : ℝ)) *
    (R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
      V₂ ^ ((r_exp : ℝ)⁻¹) / lam_a)
  let C₁ : ℝ := max A_u A_f
  have hlam_pos : 0 < lam_a := ha_ell.pos
  have hAu_nn : 0 ≤ A_u := by dsimp only [A_u]; positivity
  have hAf_nn : 0 ≤ A_f := by dsimp only [A_f]; positivity
  have hC₁_nn : 0 ≤ C₁ := le_trans hAu_nn (le_max_left _ _)
  refine ⟨β, C₁, hβ0, hβ1, hC₁_nn, ?_⟩
  intro f₀ M_f M_u Kf u hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ f₀ y - c y * W1p.value u y
  have hf₀_aesm : AEStronglyMeasurable f₀ (volume.restrict (ball x₀ r₂)) :=
    (hf₀_hold.continuousOn hθ_pos_nn).aestronglyMeasurable measurableSet_ball
  have hf_aesm : AEStronglyMeasurable f (volume.restrict (ball x₀ r₂)) :=
    hf₀_aesm.sub (hc_aesm.mul (Lp.aestronglyMeasurable (W1p.value u)))
  have hf_ae_bd : ∀ᵐ y ∂volume.restrict (ball x₀ r₂), ‖f y‖ ≤ M_f + M_c * M_u := by
    filter_upwards [ae_restrict_mem measurableSet_ball, hu_bd] with y hy huy
    rw [Real.norm_eq_abs]
    calc |f₀ y - c y * W1p.value u y| ≤ |f₀ y| + |c y * W1p.value u y| := abs_sub _ _
      _ = |f₀ y| + |c y| * |W1p.value u y| := by rw [abs_mul]
      _ ≤ M_f + M_c * M_u := add_le_add (hf₀_bd y hy)
          (mul_le_mul (hc_bd y hy) huy (abs_nonneg _) hMc)
  have hfin_inst : IsFiniteMeasure (volume.restrict (ball x₀ r₂)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hfin₂⟩
  have hf_memLp_r : MemLp f (r_exp : ℝ≥0∞) (volume.restrict (ball x₀ r₂)) := by
    let _ := hfin_inst
    exact MemLp.of_bound hf_aesm (M_f + M_c * M_u) hf_ae_bd
  have hf_memLp_2 : MemLp f 2 (volume.restrict (ball x₀ r₂)) := by
    let _ := hfin_inst
    exact MemLp.of_bound hf_aesm (M_f + M_c * M_u) hf_ae_bd
  have hw1p0 := weakPDE_w1p0_of_testFunction ha_ell ha_aesm hf_memLp_2 hweak
  have hdg_raw := hdg (Omega := ⟨ball x₀ r₂, isOpen_ball⟩) (a := a) (f := f) (u := u)
    (K := closedBall x₀ (7 / 8 * r₂)) (R := R₁)
    ha_ell ha_aesm hf_memLp_r hw1p0 hR₁_pos hR₁_sub
  have hu_sq_le : √(∫ y in ball x₀ r₂, W1p.value u y ^ 2) ≤ √V₂ * M_u := by
    have hint_le : ∫ y in ball x₀ r₂, W1p.value u y ^ 2 ≤ V₂ * M_u ^ 2 := by
      have hint_u2 : IntegrableOn (fun y ↦ W1p.value u y ^ 2) (ball x₀ r₂) volume :=
        (Lp.memLp (W1p.value u)).integrable_sq
      have hint_c : IntegrableOn (fun _ ↦ M_u ^ 2) (ball x₀ r₂) volume :=
        integrableOn_const (hs := hfin₂.ne)
      have hmono := integral_mono_ae hint_u2 hint_c (by
        filter_upwards [hu_bd] with y hy
        rw [← sq_abs (W1p.value u y)]
        exact pow_le_pow_left₀ (abs_nonneg _) hy 2)
      simpa only [setIntegral_const, smul_eq_mul, V₂] using hmono
    calc √(∫ y in ball x₀ r₂, W1p.value u y ^ 2)
        ≤ √(V₂ * M_u ^ 2) := Real.sqrt_le_sqrt hint_le
      _ = √V₂ * √(M_u ^ 2) := Real.sqrt_mul hV₂_nn _
      _ = √V₂ * M_u := by rw [Real.sqrt_sq hMu]
  have hf_lp_le : (eLpNorm f (r_exp : ℝ≥0∞) (volume.restrict (ball x₀ r₂))).toReal ≤
      V₂ ^ ((r_exp : ℝ)⁻¹) * (M_f + M_c * M_u) := by
    have h1 := eLpNorm_le_of_ae_bound (p := (r_exp : ℝ≥0∞)) hf_aesm hf_ae_bd
    rw [Measure.restrict_apply_univ] at h1
    have hne_top : volume (ball x₀ r₂) ^ ((r_exp : ℝ≥0∞).toReal)⁻¹ *
        ENNReal.ofReal (M_f + M_c * M_u) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by positivity) hfin₂.ne)
        ENNReal.ofReal_ne_top
    have h2 := ENNReal.toReal_mono hne_top h1
    rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow,
      ENNReal.toReal_ofReal (by positivity), ENNReal.coe_toReal] at h2
    exact h2
  have hK_le : C_dg * R₁ ^ (-(β : ℝ)) *
      (R₁ ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) *
          √(∫ y in ball x₀ r₂, W1p.value u y ^ 2) +
        R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
          (eLpNorm f (r_exp : ℝ≥0∞) (volume.restrict (ball x₀ r₂))).toReal / lam_a) ≤
      C₁ * (M_u + M_f) := by
    have hstep1 : C_dg * R₁ ^ (-(β : ℝ)) *
        (R₁ ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) *
            √(∫ y in ball x₀ r₂, W1p.value u y ^ 2) +
          R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
            (eLpNorm f (r_exp : ℝ≥0∞) (volume.restrict (ball x₀ r₂))).toReal / lam_a) ≤
        A_u * M_u + A_f * M_f := by
      have hmid : R₁ ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) *
            √(∫ y in ball x₀ r₂, W1p.value u y ^ 2) +
          R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
            (eLpNorm f (r_exp : ℝ≥0∞) (volume.restrict (ball x₀ r₂))).toReal / lam_a ≤
          R₁ ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) * (√V₂ * M_u) +
          R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
            (V₂ ^ ((r_exp : ℝ)⁻¹) * (M_f + M_c * M_u)) / lam_a := by
        gcongr
      calc C_dg * R₁ ^ (-(β : ℝ)) * _
          ≤ C_dg * R₁ ^ (-(β : ℝ)) *
              (R₁ ^ (-(Fintype.card (Fin (m + 1)) : ℝ) / 2) * (√V₂ * M_u) +
                R₁ ^ (2 - (Fintype.card (Fin (m + 1)) : ℝ) / (r_exp : ℝ)) *
                  (V₂ ^ ((r_exp : ℝ)⁻¹) * (M_f + M_c * M_u)) / lam_a) :=
            mul_le_mul_of_nonneg_left hmid (by positivity)
        _ = A_u * M_u + A_f * M_f := by dsimp only [A_u, A_f]; ring
    calc _ ≤ A_u * M_u + A_f * M_f := hstep1
      _ ≤ C₁ * M_u + C₁ * M_f :=
          add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hMu)
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hMf)
      _ = C₁ * (M_u + M_f) := by ring
  have hhold_final : HolderOnWith (C₁ * (M_u + M_f)).toNNReal β
      (preciseRepresentative volume (W1p.value u)) (closedBall x₀ (7 / 8 * r₂)) :=
    hdg_raw.mono_const (Real.toNNReal_le_toNNReal hK_le)
  refine ⟨hhold_final, ?_⟩
  have hsub_cb : closedBall x₀ (7 / 8 * r₂) ⊆ ball x₀ r₂ :=
    closedBall_subset_ball (by linarith)
  have hup_ae : ∀ᵐ y ∂volume.restrict (closedBall x₀ (7 / 8 * r₂)),
      |preciseRepresentative volume (W1p.value u) y| ≤ M_u := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hsub_cb hu_bd
    have h2 := ae_restrict_of_ae_restrict_of_subset hsub_cb (W1p.ae_eq_preciseRepresentative u)
    filter_upwards [h1, h2] with y hbd heq
    rwa [← heq]
  exact abs_le_of_ae_le_of_continuousOn_closedBall (by linarith)
    (hhold_final.continuousOn hβ0) hup_ae

/-- Stage 2a: yields an intermediate exponent `α₁ ∈ (0, 1)` and linear `α₁`-Hölder control
on the precise representative of the gradient on `closedBall x₀ (3 / 4 * r₂)`. -/
private lemma stage2a_grad_holder {m : ℕ} {θ lam_a Lam_a r₂ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₂ : 0 < r₂)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {Ka : ℝ≥0}
    (ha_ell : UniformlyEllipticOn (ball x₀ r₂) a lam_a Lam_a)
    (ha_hold : HolderOnWith Ka θ.toNNReal (fun y ↦ matrixBilinearForm (a y)) (ball x₀ r₂))
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_c : ℝ} {Kc : ℝ≥0}
    (hMc : 0 ≤ M_c) (hc_bd : ∀ y ∈ ball x₀ r₂, |c y| ≤ M_c)
    (hc_hold : HolderOnWith Kc θ.toNNReal c (ball x₀ r₂)) :
    ∃ (α₁ : ℝ≥0) (C_g : ℝ), (0 : ℝ≥0) < α₁ ∧ α₁ < 1 ∧ 0 ≤ C_g ∧
      ∀ {f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_f M_u : ℝ} {Kf : ℝ≥0}
        {u : W1p volume ⟨ball x₀ r₂, isOpen_ball⟩ 2},
        0 ≤ M_f → 0 ≤ M_u →
        (∀ y ∈ ball x₀ r₂, |f₀ y| ≤ M_f) →
        HolderOnWith Kf θ.toNNReal f₀ (ball x₀ r₂) →
        (∀ᵐ y ∂volume.restrict (ball x₀ r₂), |W1p.value u y| ≤ M_u) →
        (∀ φ : 𝓓(⟨ball x₀ r₂, isOpen_ball⟩, ℝ),
          energyFormH1 a 0 0 u
            (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₂, isOpen_ball⟩ 2 φ) =
          ∫ y in ball x₀ r₂,
            (f₀ y - c y * W1p.value u y) *
              (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) →
        HolderOnWith (C_g * (‖u‖ + M_u + M_f + (Kf : ℝ))).toNNReal α₁
          (preciseRepresentative volume
            (W1p.gradient (W1p.restrictL (show (⟨ball x₀ (7 / 8 * r₂), isOpen_ball⟩ :
              Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ ⟨ball x₀ r₂, isOpen_ball⟩ from
              ball_subset_ball (by linarith)) u) :
              EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))))
          (closedBall x₀ (3 / 4 * r₂)) := by
  obtain ⟨β, C₁, hβ0, _, hC₁_nn, hstage1⟩ :=
    stage1_degiorgi_holder hθ0 hr₂ ha_ell ha_hold hMc hc_bd hc_hold
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θnn < 1 := by
    change θ.toNNReal < 1
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr hθ1
  let α₁ : ℝ≥0 := min θnn β
  have hα₁0 : (0 : ℝ≥0) < α₁ := lt_min hθnn0 hβ0
  have hα₁1 : α₁ < 1 := lt_of_le_of_lt (min_le_left _ _) hθnn1
  let r₃ : ℝ := 7 / 8 * r₂
  let r₄ : ℝ := 3 / 4 * r₂
  let R₂ : ℝ := r₂ / 16
  have hr₃ : 0 < r₃ := by dsimp only [r₃]; linarith
  have hR₂ : 0 < R₂ := by dsimp only [R₂]; linarith
  have hB₃B₂ :
      (⟨ball x₀ r₃, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      ⟨ball x₀ r₂, isOpen_ball⟩ := ball_subset_ball (by dsimp only [r₃]; linarith)
  have hthick_sub : thickening R₂ (closedBall x₀ r₄) ⊆ ball x₀ r₃ :=
    thickening_closedBall_subset_ball (by dsimp only [r₃, r₄, R₂]; linarith)
  let dθ : ℝ := (2 * r₃) ^ ((θnn : ℝ) - (α₁ : ℝ))
  let dβ : ℝ := (2 * r₃) ^ ((β : ℝ) - (α₁ : ℝ))
  let Ka₁ : ℝ≥0 := ((Ka : ℝ) * dθ).toNNReal
  let M_a : ℝ := (Ka₁ : ℝ) * R₂ ^ (α₁ : ℝ)
  obtain ⟨C_sc, hCsc_nn, hsc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) hα₁0 hα₁1 (lam := lam_a) (Lam := Lam_a) (M := M_a)
  have ha_hold₃ :
      HolderOnWith Ka₁ α₁ (fun y ↦ matrixBilinearForm (a y)) (ball x₀ r₃) :=
    holderOnWith_of_le_exponent hr₃ ball_subset_closedBall (min_le_left _ _)
      (ha_hold.mono hB₃B₂)
  have hc_hold₃ : HolderOnWith ((Kc : ℝ) * dθ).toNNReal α₁ c (ball x₀ r₃) :=
    holderOnWith_of_le_exponent hr₃ ball_subset_closedBall (min_le_left _ _)
      (hc_hold.mono hB₃B₂)
  let cG_Kf : ℝ := r₃ * dθ
  let cG_Mu : ℝ :=
    r₃ * ((Kc : ℝ) * dθ + M_c * C₁ * dβ) + (2 * r₃) ^ (1 - (α₁ : ℝ)) * M_c
  let cG_Mf : ℝ := r₃ * (M_c * C₁ * dβ) + (2 * r₃) ^ (1 - (α₁ : ℝ))
  let cG : ℝ := max (max cG_Kf cG_Mu) cG_Mf
  have hcG_nn : 0 ≤ cG := le_trans (by dsimp only [cG_Kf, dθ]; positivity)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  let C_g : ℝ := C_sc * (cG + R₂ ^ (-(((m : ℝ) + 1) / 2 + (α₁ : ℝ))))
  have hCg_nn : 0 ≤ C_g := by dsimp only [C_g]; positivity
  refine ⟨α₁, C_g, hα₁0, hα₁1, hCg_nn, ?_⟩
  intro f₀ M_f M_u Kf u hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  obtain ⟨hup_hold_cb, hup_bd_cb⟩ := hstage1 hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  let u_p : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := preciseRepresentative volume (W1p.value u)
  have hup_hold₃ : HolderOnWith (((C₁ * (M_u + M_f)).toNNReal : ℝ) * dβ).toNNReal α₁ u_p
      (ball x₀ r₃) :=
    holderOnWith_of_le_exponent hr₃ ball_subset_closedBall (min_le_right _ _)
      (hup_hold_cb.mono ball_subset_closedBall)
  have hf₀_hold₃ : HolderOnWith ((Kf : ℝ) * dθ).toNNReal α₁ f₀ (ball x₀ r₃) :=
    holderOnWith_of_le_exponent hr₃ ball_subset_closedBall (min_le_left _ _)
      (hf₀_hold.mono hB₃B₂)
  let h₁ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ f₀ y - c y * u_p y
  have hh₁_bd : ∀ y ∈ ball x₀ r₃, |h₁ y| ≤ M_f + M_c * M_u := fun y hy ↦ by
    calc |f₀ y - c y * u_p y| ≤ |f₀ y| + |c y * u_p y| := abs_sub _ _
      _ = |f₀ y| + |c y| * |u_p y| := by rw [abs_mul]
      _ ≤ M_f + M_c * M_u := add_le_add (hf₀_bd y (hB₃B₂ hy))
          (mul_le_mul (hc_bd y (hB₃B₂ hy)) (hup_bd_cb y (ball_subset_closedBall hy))
            (abs_nonneg _) hMc)
  have hh₁_hold := holderOnWith_sub_mul hMc hMu hf₀_hold₃
    (fun y hy ↦ hc_bd y (hB₃B₂ hy)) hc_hold₃
    (fun y hy ↦ hup_bd_cb y (ball_subset_closedBall hy)) hup_hold₃
  let G₁ := verticalAntiderivative m x₀ h₁
  have hG₁_hold := holderOnWith_verticalAntiderivative hr₃ hα₁0 hα₁1.le (by positivity)
    hh₁_bd hh₁_hold
  let u₃ : W1p volume ⟨ball x₀ r₃, isOpen_ball⟩ 2 := W1p.restrictL hB₃B₂ u
  have hu₃_weak : ∀ φ : 𝓓(⟨ball x₀ r₃, isOpen_ball⟩, ℝ),
      energyFormH1 a 0 0 u₃
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₃, isOpen_ball⟩ 2 φ) =
      ∫ y in ball x₀ r₃,
        ⟪G₁ y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ := fun φ ↦ by
    rw [energyFormH1_restrictL_ofTestFunction hB₃B₂ φ, hweak]
    change ∫ y in ball x₀ r₂, (f₀ y - c y * W1p.value u y) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = _
    have hset : ∫ y in ball x₀ r₂, (f₀ y - c y * W1p.value u y) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y =
        ∫ y in ball x₀ r₃, h₁ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
      have hdiff0 : ∫ y in ball x₀ r₂, (f₀ y - c y * W1p.value u y) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y =
          ∫ y in ball x₀ r₃, (f₀ y - c y * W1p.value u y) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet
          hB₃B₂ (Eventually.of_forall fun y hy ↦ ?_)
        have h0 : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hy.2 (φ.tsupport_subset hmem)
        simp [h0]
      rw [hdiff0]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₃B₂
        (W1p.ae_eq_preciseRepresentative u)] with y hy
      simp only [h₁, u_p, hy]
    rw [hset]
    exact (setIntegral_inner_verticalAntiderivative_gradient hr₃
      (hh₁_hold.continuousOn hα₁0) (hG₁_hold.continuousOn hα₁0) φ).symm
  have hKG₁_le : ((r₃ * ((((Kf : ℝ) * dθ).toNNReal : ℝ) +
      (((Kc : ℝ) * dθ).toNNReal : ℝ) * M_u +
      M_c * ((((C₁ * (M_u + M_f)).toNNReal : ℝ) * dβ).toNNReal : ℝ)).toNNReal +
      (2 * r₃) ^ (1 - (α₁ : ℝ)) * (M_f + M_c * M_u)).toNNReal : ℝ) ≤
      cG * (M_u + M_f + (Kf : ℝ)) := by
    have hnn1 : 0 ≤ (Kf : ℝ) * dθ := by dsimp only [dθ]; positivity
    have hnn2 : 0 ≤ (Kc : ℝ) * dθ := by dsimp only [dθ]; positivity
    have hnn3 : 0 ≤ C₁ * (M_u + M_f) := by positivity
    have hnn4 : 0 ≤ C₁ * (M_u + M_f) * dβ := by dsimp only [dβ]; positivity
    have hnn5 : 0 ≤ (Kf : ℝ) * dθ + (Kc : ℝ) * dθ * M_u +
        M_c * (C₁ * (M_u + M_f) * dβ) := by positivity
    have hnn6 : 0 ≤ r₃ * ((Kf : ℝ) * dθ + (Kc : ℝ) * dθ * M_u +
        M_c * (C₁ * (M_u + M_f) * dβ)) +
        (2 * r₃) ^ (1 - (α₁ : ℝ)) * (M_f + M_c * M_u) := by positivity
    rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2, Real.coe_toNNReal _ hnn3,
      Real.coe_toNNReal _ hnn4, Real.coe_toNNReal _ hnn5, Real.coe_toNNReal _ hnn6]
    have hexpand : r₃ * ((Kf : ℝ) * dθ + (Kc : ℝ) * dθ * M_u +
        M_c * (C₁ * (M_u + M_f) * dβ)) +
        (2 * r₃) ^ (1 - (α₁ : ℝ)) * (M_f + M_c * M_u) =
        cG_Kf * (Kf : ℝ) + cG_Mu * M_u + cG_Mf * M_f := by
      dsimp only [cG_Kf, cG_Mu, cG_Mf]
      ring
    rw [hexpand]
    have h1 : cG_Kf ≤ cG := le_trans (le_max_left _ _) (le_max_left _ _)
    have h2 : cG_Mu ≤ cG := le_trans (le_max_right _ _) (le_max_left _ _)
    have h3 : cG_Mf ≤ cG := le_max_right _ _
    calc cG_Kf * (Kf : ℝ) + cG_Mu * M_u + cG_Mf * M_f
        ≤ cG * (Kf : ℝ) + cG * M_u + cG * M_f :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1 (NNReal.coe_nonneg Kf))
            (mul_le_mul_of_nonneg_right h2 hMu)) (mul_le_mul_of_nonneg_right h3 hMf)
      _ = cG * (M_u + M_f + (Kf : ℝ)) := by ring
  have hG₁_hold' :
      HolderOnWith (cG * (M_u + M_f + (Kf : ℝ))).toNNReal α₁ G₁ (ball x₀ r₃) :=
    hG₁_hold.mono_const (by
      rw [← NNReal.coe_le_coe]
      exact hKG₁_le.trans (by rw [Real.coe_toNNReal _ (by positivity)]))
  have hsc_raw := hsc (Omega := ⟨ball x₀ r₃, isOpen_ball⟩) (u := u₃) (a := a) (G := G₁)
    (Ka := Ka₁) (S := closedBall x₀ r₄) (R := R₂)
    (uniformlyEllipticOn_mono ha_ell (closedBall_subset_ball (by dsimp only [r₄]; linarith)))
    (ha_hold₃.mono hthick_sub) (hG₁_hold'.mono hthick_sub) le_rfl hu₃_weak hR₂ hthick_sub
  refine hsc_raw.mono_const (Real.toNNReal_le_toNNReal ?_)
  have hgrad3_norm_le : ‖W1p.gradient u₃‖ ≤ ‖u‖ :=
    (W1p.norm_gradient_le u₃).trans (W1p.norm_restrictL_le hB₃B₂ u)
  have hKf_nn : (0 : ℝ) ≤ (Kf : ℝ) := NNReal.coe_nonneg Kf
  have hS_ge_u : ‖u‖ ≤ ‖u‖ + M_u + M_f + (Kf : ℝ) := by linarith
  have hS_ge_rest : M_u + M_f + (Kf : ℝ) ≤ ‖u‖ + M_u + M_f + (Kf : ℝ) := by
    linarith [norm_nonneg u]
  rw [Real.coe_toNNReal _ (by positivity)]
  calc C_sc * (cG * (M_u + M_f + (Kf : ℝ)) +
          R₂ ^ (-(((m : ℝ) + 1) / 2 + (α₁ : ℝ))) * ‖W1p.gradient u₃‖)
      ≤ C_sc * (cG * (‖u‖ + M_u + M_f + (Kf : ℝ)) +
          R₂ ^ (-(((m : ℝ) + 1) / 2 + (α₁ : ℝ))) *
            (‖u‖ + M_u + M_f + (Kf : ℝ))) := by
        gcongr
        exact hgrad3_norm_le.trans hS_ge_u
    _ = C_g * (‖u‖ + M_u + M_f + (Kf : ℝ)) := by dsimp only [C_g]; ring

/-- Stage 2 (intermediate divergence-form Schauder): produces a $C^1$ representative on
$B(x_0, \frac{3}{4} r_2)$ with linear gradient bound and $\theta$-Hölder bound on its value. -/
private lemma stage2_c1_lipschitz {m : ℕ} {θ lam_a Lam_a r₂ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₂ : 0 < r₂)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {Ka : ℝ≥0}
    (ha_ell : UniformlyEllipticOn (ball x₀ r₂) a lam_a Lam_a)
    (ha_hold : HolderOnWith Ka θ.toNNReal (fun y ↦ matrixBilinearForm (a y)) (ball x₀ r₂))
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_c : ℝ} {Kc : ℝ≥0}
    (hMc : 0 ≤ M_c) (hc_bd : ∀ y ∈ ball x₀ r₂, |c y| ≤ M_c)
    (hc_hold : HolderOnWith Kc θ.toNNReal c (ball x₀ r₂)) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ {f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_f M_u : ℝ} {Kf : ℝ≥0}
        {u : W1p volume ⟨ball x₀ r₂, isOpen_ball⟩ 2},
        0 ≤ M_f → 0 ≤ M_u →
        (∀ y ∈ ball x₀ r₂, |f₀ y| ≤ M_f) →
        HolderOnWith Kf θ.toNNReal f₀ (ball x₀ r₂) →
        (∀ᵐ y ∂volume.restrict (ball x₀ r₂), |W1p.value u y| ≤ M_u) →
        (∀ φ : 𝓓(⟨ball x₀ r₂, isOpen_ball⟩, ℝ),
          energyFormH1 a 0 0 u
            (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₂, isOpen_ball⟩ 2 φ) =
          ∫ y in ball x₀ r₂,
            (f₀ y - c y * W1p.value u y) *
              (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) →
        ∃ u_rep : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContDiffOn ℝ 1 u_rep (ball x₀ (3 / 4 * r₂)) ∧
          W1p.value u =ᵐ[volume.restrict (ball x₀ (3 / 4 * r₂))] u_rep ∧
          (∀ y ∈ ball x₀ (3 / 4 * r₂),
            HasFDerivAt u_rep (innerSL ℝ (preciseRepresentative volume
              (W1p.gradient (W1p.restrictL (show (⟨ball x₀ (7 / 8 * r₂), isOpen_ball⟩ :
                Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤ ⟨ball x₀ r₂, isOpen_ball⟩ from
                ball_subset_ball (by linarith)) u) :
                EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) y)) y) ∧
          (∀ y ∈ ball x₀ (3 / 4 * r₂), |u_rep y| ≤ M_u) ∧
          (∀ y ∈ ball x₀ (3 / 4 * r₂),
            ‖fderiv ℝ u_rep y‖ ≤ C₂ * (‖u‖ + M_u + M_f + (Kf : ℝ))) ∧
          HolderOnWith (C₂ * (‖u‖ + M_u + M_f + (Kf : ℝ))).toNNReal θ.toNNReal u_rep
            (ball x₀ (3 / 4 * r₂)) := by
  obtain ⟨α₁, C_g, hα₁0, _, hCg_nn, h2a⟩ :=
    stage2a_grad_holder hθ0 hθ1 hr₂ ha_ell ha_hold hMc hc_bd hc_hold
  let r₃ : ℝ := 7 / 8 * r₂
  let r₄ : ℝ := 3 / 4 * r₂
  have hr₄ : 0 < r₄ := by dsimp only [r₄]; linarith
  have hB₃B₂ :
      (⟨ball x₀ r₃, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      ⟨ball x₀ r₂, isOpen_ball⟩ := ball_subset_ball (by dsimp only [r₃]; linarith)
  have hB₄B₃ :
      (⟨ball x₀ r₄, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      ⟨ball x₀ r₃, isOpen_ball⟩ := ball_subset_ball (by dsimp only [r₃, r₄]; linarith)
  let V₄ : ℝ := volume.real (ball x₀ r₄)
  have hV₄_pos : 0 < V₄ :=
    ENNReal.toReal_pos (measure_ball_pos volume x₀ hr₄).ne' measure_ball_lt_top.ne
  let C_grad₁ : ℝ := (√V₄)⁻¹ + C_g * (2 * r₄) ^ (α₁ : ℝ)
  have hCgrad₁_nn : 0 ≤ C_grad₁ := by dsimp only [C_grad₁]; positivity
  let C₂ : ℝ := max C_grad₁ (C_grad₁ * (2 * r₄) ^ (1 - θ))
  have hC₂_nn : 0 ≤ C₂ := le_trans hCgrad₁_nn (le_max_left _ _)
  refine ⟨C₂, hC₂_nn, ?_⟩
  intro f₀ M_f M_u Kf u hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  have hsc_raw := h2a hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  let u₃ : W1p volume ⟨ball x₀ r₃, isOpen_ball⟩ 2 := W1p.restrictL hB₃B₂ u
  let g_p : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
    preciseRepresentative volume (W1p.gradient u₃ :
      EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
  have hgp_ae₃ : (W1p.gradient u₃ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1))) =ᵐ[volume.restrict (ball x₀ r₃)] g_p :=
    ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient u₃)
  have hweak_fderiv₄ : HasWeakFDerivOn volume ⟨ball x₀ r₄, isOpen_ball⟩
      (W1p.value u₃) (fun y ↦ innerSL ℝ (g_p y)) := by
    refine ((W1p.hasWeakFDerivOn u₃).mono hB₄B₃).congr_ae_deriv ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₄B₃ hgp_ae₃] with y hy
    rw [hy]
  have hgp_cont₄ : ContinuousOn g_p (ball x₀ r₄) :=
    (hsc_raw.continuousOn hα₁0).mono ball_subset_closedBall
  have hinner_cont₄ : ContinuousOn (fun y ↦ innerSL ℝ (g_p y)) (ball x₀ r₄) :=
    (innerSL ℝ).continuous.comp_continuousOn hgp_cont₄
  obtain ⟨u_rep, hu_cd1, hu_ae₄, hu_fderiv₄⟩ :=
    hweak_fderiv₄.exists_contDiffOn_one_ae_eq hinner_cont₄
  have hu_ae_orig : W1p.value u =ᵐ[volume.restrict (ball x₀ r₄)] u_rep := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₄B₃
      (W1p.value_restrictL_ae hB₃B₂ u), hu_ae₄] with y h1 h2
    exact h1.symm.trans h2
  have hu_rep_bd : ∀ y ∈ ball x₀ r₄, |u_rep y| ≤ M_u := by
    have hbd_ae : ∀ᵐ y ∂volume.restrict (ball x₀ r₄), |u_rep y| ≤ M_u := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (hB₄B₃.trans hB₃B₂) hu_bd,
        hu_ae_orig] with y hbd heq
      rwa [← heq]
    exact abs_le_of_ae_le_of_continuousOn_ball hu_cd1.continuousOn hbd_ae
  let u₄ : W1p volume ⟨ball x₀ r₄, isOpen_ball⟩ 2 := W1p.restrictL hB₄B₃ u₃
  have hgp_ae₄ : g_p =ᵐ[volume.restrict (ball x₀ r₄)] W1p.gradient u₄ := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hB₄B₃ hgp_ae₃,
      W1p.gradient_restrictL_ae hB₄B₃ u₃] with y h1 h2
    exact h1.symm.trans h2.symm
  have hgp_pt := norm_le_of_holderOnWith_and_l2 hr₄ hα₁0 hsc_raw hgp_ae₄
  have hgrad_norm_le : ‖W1p.gradient u₄‖ ≤ ‖u‖ :=
    (W1p.norm_gradient_le u₄).trans ((W1p.norm_restrictL_le hB₄B₃ u₃).trans
      (W1p.norm_restrictL_le hB₃B₂ u))
  let S : ℝ := ‖u‖ + M_u + M_f + (Kf : ℝ)
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hfd_bd : ∀ y ∈ ball x₀ r₄, ‖fderiv ℝ u_rep y‖ ≤ C_grad₁ * S :=
    fun y hy ↦ by
      have hfd_eq : fderiv ℝ u_rep y = innerSL ℝ (g_p y) := (hu_fderiv₄ y hy).fderiv
      rw [hfd_eq, innerSL_apply_norm]
      have hpt := hgp_pt y (ball_subset_closedBall hy)
      have hKf_nn : (0 : ℝ) ≤ (Kf : ℝ) := NNReal.coe_nonneg Kf
      have hu_le_S : ‖W1p.gradient u₄‖ ≤ S := by
        dsimp only [S]; linarith
      have hcoe : ((C_g * S).toNNReal : ℝ) = C_g * S :=
        Real.coe_toNNReal _ (mul_nonneg hCg_nn hS_nn)
      rw [hcoe] at hpt
      calc ‖g_p y‖
          ≤ (√V₄)⁻¹ * ‖W1p.gradient u₄‖ + C_g * S * (2 * r₄) ^ (α₁ : ℝ) := hpt
        _ ≤ (√V₄)⁻¹ * S + C_g * S * (2 * r₄) ^ (α₁ : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hu_le_S (by positivity)) le_rfl
        _ = C_grad₁ * S := by dsimp only [C_grad₁]; ring
  have hu_hold_θ : HolderOnWith (C₂ * S).toNNReal θ.toNNReal u_rep (ball x₀ r₄) := by
    have hlip : ∀ y₁ ∈ ball x₀ r₄, ∀ y₂ ∈ ball x₀ r₄,
        ‖u_rep y₁ - u_rep y₂‖ ≤ (C_grad₁ * S) * ‖y₁ - y₂‖ :=
      fun y₁ hy₁ y₂ hy₂ ↦
        (convex_ball x₀ r₄).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz ↦ (hu_fderiv₄ z hz).differentiableAt)
          (fun z hz ↦ hfd_bd z hz) hy₂ hy₁
    refine holderOnWith_of_norm_sub_le (mul_nonneg hC₂_nn hS_nn) fun y₁ hy₁ y₂ hy₂ ↦ ?_
    have hdist_le : ‖y₁ - y₂‖ ≤ 2 * r₄ := by
      rw [← dist_eq_norm]
      calc dist y₁ y₂ ≤ dist y₁ x₀ + dist x₀ y₂ := dist_triangle y₁ x₀ y₂
        _ = dist y₁ x₀ + dist y₂ x₀ := by rw [dist_comm x₀ y₂]
        _ ≤ r₄ + r₄ := add_le_add (mem_ball.mp hy₁).le (mem_ball.mp hy₂).le
        _ = 2 * r₄ := by ring
    have h1θ : 0 ≤ 1 - θ := by linarith
    have hpow : ‖y₁ - y₂‖ ≤
        (2 * r₄) ^ (1 - θ) * ‖y₁ - y₂‖ ^ (θ.toNNReal : ℝ) := by
      rw [Real.coe_toNNReal θ hθ0.le]
      by_cases h0 : ‖y₁ - y₂‖ = 0
      · rw [h0]; positivity
      · have hpos : 0 < ‖y₁ - y₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have hsp : ‖y₁ - y₂‖ = ‖y₁ - y₂‖ ^ (1 - θ) * ‖y₁ - y₂‖ ^ θ := by
          rw [← Real.rpow_add hpos, sub_add_cancel, Real.rpow_one]
        conv_lhs => rw [hsp]
        gcongr
    calc ‖u_rep y₁ - u_rep y₂‖
        ≤ (C_grad₁ * S) * ‖y₁ - y₂‖ := hlip y₁ hy₁ y₂ hy₂
      _ ≤ (C_grad₁ * S) * ((2 * r₄) ^ (1 - θ) * ‖y₁ - y₂‖ ^ (θ.toNNReal : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg hCgrad₁_nn hS_nn)
      _ = (C_grad₁ * (2 * r₄) ^ (1 - θ)) * S *
            ‖y₁ - y₂‖ ^ (θ.toNNReal : ℝ) := by ring
      _ ≤ C₂ * S * ‖y₁ - y₂‖ ^ (θ.toNNReal : ℝ) := by
          gcongr
          exact le_max_right _ _
  refine ⟨u_rep, hu_cd1, hu_ae_orig, hu_fderiv₄, hu_rep_bd, ?_, hu_hold_θ⟩
  intro y hy
  exact (hfd_bd y hy).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)

/-- **Local $C^{1,\theta}$ regularity and uniform linear gradient estimate for divergence-form
weak solutions on a ball.**

Given a uniformly elliptic $\theta$-Hölder principal matrix $a$ and bounded $\theta$-Hölder
zero-order coefficient $c$ on $B(x_0, r_2)$, there exists a constant $C_{\mathrm{grad}} \ge 0$
independent of $(f_0, u)$ such that every weak solution $u \in H^1(B(x_0, r_2))$ of
$-\mathrm{div}(a \nabla u) + c u = f_0$ with bounded $\theta$-Hölder $f_0$ and a.e.-bounded
$|u| \le M_u$ admits a $C^{1,\theta}$ representative $u_{\mathrm{rep}}$ on $B(x_0, r_2 / 2)$
whose value, gradient, and $\theta$-Hölder gradient seminorm are controlled linearly by
$\|u\|_{H^1} + M_u + M_f + K_f$. -/
theorem exists_c1Holder_representative_of_weakPDE {m : ℕ} {θ lam_a Lam_a r₂ : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hr₂ : 0 < r₂)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    {a : EuclideanSpace ℝ (Fin (m + 1)) → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ}
    {Ka : ℝ≥0}
    (ha_ell : UniformlyEllipticOn (ball x₀ r₂) a lam_a Lam_a)
    (ha_hold : HolderOnWith Ka θ.toNNReal (fun y ↦ matrixBilinearForm (a y)) (ball x₀ r₂))
    {c : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_c : ℝ} {Kc : ℝ≥0}
    (hMc : 0 ≤ M_c) (hc_bd : ∀ y ∈ ball x₀ r₂, |c y| ≤ M_c)
    (hc_hold : HolderOnWith Kc θ.toNNReal c (ball x₀ r₂)) :
    ∃ C_grad : ℝ, 0 ≤ C_grad ∧
      ∀ {f₀ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M_f M_u : ℝ} {Kf : ℝ≥0}
        {u : W1p volume ⟨ball x₀ r₂, isOpen_ball⟩ 2},
        0 ≤ M_f → 0 ≤ M_u →
        (∀ y ∈ ball x₀ r₂, |f₀ y| ≤ M_f) →
        HolderOnWith Kf θ.toNNReal f₀ (ball x₀ r₂) →
        (∀ᵐ y ∂volume.restrict (ball x₀ r₂), |W1p.value u y| ≤ M_u) →
        (∀ φ : 𝓓(⟨ball x₀ r₂, isOpen_ball⟩, ℝ),
          energyFormH1 a 0 0 u
            (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₂, isOpen_ball⟩ 2 φ) =
          ∫ y in ball x₀ r₂,
            (f₀ y - c y * W1p.value u y) *
              (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y) →
        ∃ u_rep : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
          ContDiffOn ℝ 1 u_rep (ball x₀ (r₂ / 2)) ∧
          W1p.value u =ᵐ[volume.restrict (ball x₀ (r₂ / 2))] u_rep ∧
          W1p.gradient u =ᵐ[volume.restrict (ball x₀ (r₂ / 2))]
            (fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
              (fderiv ℝ u_rep y)) ∧
          (∀ y ∈ ball x₀ (r₂ / 2), |u_rep y| ≤ M_u) ∧
          (∀ y ∈ ball x₀ (r₂ / 2),
            ‖fderiv ℝ u_rep y‖ ≤ C_grad * (‖u‖ + M_u + M_f + (Kf : ℝ))) ∧
          HolderOnWith (C_grad * (‖u‖ + M_u + M_f + (Kf : ℝ))).toNNReal θ.toNNReal
            (fderiv ℝ u_rep) (ball x₀ (r₂ / 2)) := by
  obtain ⟨C₂, hC₂_nn, hstage2⟩ :=
    stage2_c1_lipschitz hθ0 hθ1 hr₂ ha_ell ha_hold hMc hc_bd hc_hold
  let θnn : ℝ≥0 := θ.toNNReal
  have hθnn0 : (0 : ℝ≥0) < θnn := Real.toNNReal_pos.mpr hθ0
  have hθnn1 : θnn < 1 := by
    change θ.toNNReal < 1
    rw [← Real.toNNReal_one]
    exact (Real.toNNReal_lt_toNNReal_iff zero_lt_one).mpr hθ1
  let r₃ : ℝ := 7 / 8 * r₂
  let r₄ : ℝ := 3 / 4 * r₂
  let r₆ : ℝ := r₂ / 2
  let R₃ : ℝ := r₂ / 8
  have hr₄ : 0 < r₄ := by dsimp only [r₄]; linarith
  have hR₃ : 0 < R₃ := by dsimp only [R₃]; linarith
  have hB₃B₂ :
      (⟨ball x₀ r₃, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      ⟨ball x₀ r₂, isOpen_ball⟩ := ball_subset_ball (by dsimp only [r₃]; linarith)
  have hB₄B₂ :
      (⟨ball x₀ r₄, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      ⟨ball x₀ r₂, isOpen_ball⟩ := ball_subset_ball (by dsimp only [r₄]; linarith)
  have hB₆B₄ :
      (⟨ball x₀ r₆, isOpen_ball⟩ : Opens (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      ⟨ball x₀ r₄, isOpen_ball⟩ := ball_subset_ball (by dsimp only [r₄, r₆]; linarith)
  have hthick_sub : thickening R₃ (ball x₀ r₆) ⊆ ball x₀ r₄ :=
    thickening_ball_subset_ball (by dsimp only [r₄, r₆, R₃]; linarith)
  let M_a : ℝ := (Ka : ℝ) * R₃ ^ (θnn : ℝ)
  obtain ⟨C_sc, hCsc_nn, hsc⟩ :=
    exists_holderOnWith_preciseRepresentative_gradient_of_holderOnWith_matrixBilinearForm
      (n := m) hθnn0 hθnn1 (lam := lam_a) (Lam := Lam_a) (M := M_a)
  let cG2 : ℝ :=
    r₄ * (1 + (Kc : ℝ) + M_c * C₂) + (2 * r₄) ^ (1 - (θnn : ℝ)) * (1 + M_c)
  have hcG2_nn : 0 ≤ cG2 := by dsimp only [cG2]; positivity
  let C_sc_tot : ℝ := C_sc * (cG2 + R₃ ^ (-(((m : ℝ) + 1) / 2 + (θnn : ℝ))))
  have hCsc_tot_nn : 0 ≤ C_sc_tot := by dsimp only [C_sc_tot]; positivity
  let C_grad : ℝ := max C₂ C_sc_tot
  have hCgrad_nn : 0 ≤ C_grad := le_trans hC₂_nn (le_max_left _ _)
  refine ⟨C_grad, hCgrad_nn, ?_⟩
  intro f₀ M_f M_u Kf u hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  obtain ⟨u_rep, hu_cd1, hu_ae₄, hu_fderiv₄, hu_rep_bd, hfd_bd₄, hu_hold₄⟩ :=
    hstage2 hMf hMu hf₀_bd hf₀_hold hu_bd hweak
  let h₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦ f₀ y - c y * u_rep y
  have hh₂_bd : ∀ y ∈ ball x₀ r₄, |h₂ y| ≤ M_f + M_c * M_u := fun y hy ↦ by
    calc |f₀ y - c y * u_rep y| ≤ |f₀ y| + |c y * u_rep y| := abs_sub _ _
      _ = |f₀ y| + |c y| * |u_rep y| := by rw [abs_mul]
      _ ≤ M_f + M_c * M_u := add_le_add (hf₀_bd y (hB₄B₂ hy))
          (mul_le_mul (hc_bd y (hB₄B₂ hy)) (hu_rep_bd y hy) (abs_nonneg _) hMc)
  have hh₂_hold := holderOnWith_sub_mul hMc hMu (hf₀_hold.mono hB₄B₂)
    (fun y hy ↦ hc_bd y (hB₄B₂ hy)) (hc_hold.mono hB₄B₂) hu_rep_bd hu_hold₄
  let G₂ := verticalAntiderivative m x₀ h₂
  have hG₂_hold := holderOnWith_verticalAntiderivative hr₄ hθnn0 hθnn1.le (by positivity)
    hh₂_bd hh₂_hold
  let u₄ : W1p volume ⟨ball x₀ r₄, isOpen_ball⟩ 2 := W1p.restrictL hB₄B₂ u
  have hu₄_weak : ∀ φ : 𝓓(⟨ball x₀ r₄, isOpen_ball⟩, ℝ),
      energyFormH1 a 0 0 u₄
        (W1p.ofTestFunctionₗ volume ⟨ball x₀ r₄, isOpen_ball⟩ 2 φ) =
      ∫ y in ball x₀ r₄,
        ⟪G₂ y, ∇ (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y⟫_ℝ := fun φ ↦ by
    rw [energyFormH1_restrictL_ofTestFunction hB₄B₂ φ, hweak]
    change ∫ y in ball x₀ r₂, (f₀ y - c y * W1p.value u y) *
        (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = _
    have hset : ∫ y in ball x₀ r₂, (f₀ y - c y * W1p.value u y) *
          (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y =
        ∫ y in ball x₀ r₄, h₂ y * (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
      have hdiff0 : ∫ y in ball x₀ r₂, (f₀ y - c y * W1p.value u y) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y =
          ∫ y in ball x₀ r₄, (f₀ y - c y * W1p.value u y) *
            (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_ball.nullMeasurableSet
          hB₄B₂ (Eventually.of_forall fun y hy ↦ ?_)
        have h0 : (φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) y = 0 :=
          image_eq_zero_of_notMem_tsupport fun hmem ↦ hy.2 (φ.tsupport_subset hmem)
        simp [h0]
      rw [hdiff0]
      refine integral_congr_ae ?_
      filter_upwards [hu_ae₄] with y hy
      simp only [h₂, hy]
    rw [hset]
    exact (setIntegral_inner_verticalAntiderivative_gradient hr₄
      (hh₂_hold.continuousOn hθnn0) (hG₂_hold.continuousOn hθnn0) φ).symm
  let S : ℝ := ‖u‖ + M_u + M_f + (Kf : ℝ)
  have hS_nn : 0 ≤ S := by dsimp only [S]; positivity
  have hKG₂_le : ((r₄ * (((Kf : ℝ) + (Kc : ℝ) * M_u +
      M_c * ((C₂ * S).toNNReal : ℝ)).toNNReal : ℝ) +
      (2 * r₄) ^ (1 - (θnn : ℝ)) * (M_f + M_c * M_u)).toNNReal : ℝ) ≤ cG2 * S := by
    have hnn1 : 0 ≤ C₂ * S := mul_nonneg hC₂_nn hS_nn
    have hnn2 : 0 ≤ (Kf : ℝ) + (Kc : ℝ) * M_u + M_c * (C₂ * S) := by positivity
    have hnn3 : 0 ≤ r₄ * ((Kf : ℝ) + (Kc : ℝ) * M_u + M_c * (C₂ * S)) +
        (2 * r₄) ^ (1 - (θnn : ℝ)) * (M_f + M_c * M_u) := by positivity
    rw [Real.coe_toNNReal _ hnn1, Real.coe_toNNReal _ hnn2, Real.coe_toNNReal _ hnn3]
    have hKf_nn : (0 : ℝ) ≤ (Kf : ℝ) := NNReal.coe_nonneg Kf
    have hKf_le : (Kf : ℝ) ≤ S := by dsimp only [S]; linarith [norm_nonneg u]
    have hMu_le : M_u ≤ S := by dsimp only [S]; linarith [norm_nonneg u, hKf_nn]
    have hMf_le : M_f ≤ S := by dsimp only [S]; linarith [norm_nonneg u, hKf_nn]
    calc r₄ * ((Kf : ℝ) + (Kc : ℝ) * M_u + M_c * (C₂ * S)) +
            (2 * r₄) ^ (1 - (θnn : ℝ)) * (M_f + M_c * M_u)
        ≤ r₄ * (S + (Kc : ℝ) * S + M_c * (C₂ * S)) +
            (2 * r₄) ^ (1 - (θnn : ℝ)) * (S + M_c * S) := by gcongr
      _ = cG2 * S := by dsimp only [cG2]; ring
  have hG₂_hold' : HolderOnWith (cG2 * S).toNNReal θnn G₂ (ball x₀ r₄) :=
    hG₂_hold.mono_const (by
      rw [← NNReal.coe_le_coe]
      exact hKG₂_le.trans (by rw [Real.coe_toNNReal _ (by positivity)]))
  have hsc_raw := hsc (Omega := ⟨ball x₀ r₄, isOpen_ball⟩) (u := u₄) (a := a) (G := G₂)
    (Ka := Ka) (S := ball x₀ r₆) (R := R₃)
    (uniformlyEllipticOn_mono ha_ell (hB₆B₄.trans hB₄B₂))
    (ha_hold.mono (hthick_sub.trans hB₄B₂))
    (hG₂_hold'.mono hthick_sub) le_rfl hu₄_weak hR₃ hthick_sub
  let u₃ : W1p volume ⟨ball x₀ r₃, isOpen_ball⟩ 2 := W1p.restrictL hB₃B₂ u
  have hg_eq_ae : (W1p.gradient u₃ : EuclideanSpace ℝ (Fin (m + 1)) →
      EuclideanSpace ℝ (Fin (m + 1))) =ᵐ[volume.restrict (ball x₀ r₄)]
      W1p.gradient u₄ := by
    have h43 : ball x₀ r₄ ⊆ ball x₀ r₃ :=
      ball_subset_ball (by dsimp only [r₃, r₄]; linarith)
    have h1 := ae_restrict_of_ae_restrict_of_subset h43 (W1p.gradient_restrictL_ae hB₃B₂ u)
    filter_upwards [h1, W1p.gradient_restrictL_ae hB₄B₂ u] with y h1y h2y
    exact h1y.trans h2y.symm
  have hg_eq_pt : ∀ y ∈ ball x₀ r₆,
      preciseRepresentative volume (W1p.gradient u₃ :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) y =
      preciseRepresentative volume (W1p.gradient u₄ :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1))) y := fun y hy ↦
    preciseRepresentative_congr_ae_nhds (isOpen_ball.mem_nhds (hB₆B₄ hy)) hg_eq_ae
  have hKsc_le : (C_sc * (((cG2 * S).toNNReal : ℝ) +
      R₃ ^ (-(((m : ℝ) + 1) / 2 + (θnn : ℝ))) * ‖W1p.gradient u₄‖)).toNNReal ≤
      (C_grad * S).toNNReal := by
    refine Real.toNNReal_le_toNNReal ?_
    have hKf_nn : (0 : ℝ) ≤ (Kf : ℝ) := NNReal.coe_nonneg Kf
    have hgu4_le : ‖W1p.gradient u₄‖ ≤ S := by
      have h1 : ‖W1p.gradient u₄‖ ≤ ‖u‖ :=
        (W1p.norm_gradient_le u₄).trans (W1p.norm_restrictL_le hB₄B₂ u)
      dsimp only [S]
      linarith
    rw [Real.coe_toNNReal _ (by positivity)]
    calc C_sc * (cG2 * S + R₃ ^ (-(((m : ℝ) + 1) / 2 + (θnn : ℝ))) * ‖W1p.gradient u₄‖)
        ≤ C_sc * (cG2 * S + R₃ ^ (-(((m : ℝ) + 1) / 2 + (θnn : ℝ))) * S) := by gcongr
      _ = C_sc_tot * S := by dsimp only [C_sc_tot]; ring
      _ ≤ C_grad * S := mul_le_mul_of_nonneg_right (le_max_right _ _) hS_nn
  have hgp2_hold : HolderOnWith (C_grad * S).toNNReal θnn
      (preciseRepresentative volume (W1p.gradient u₄ :
        EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))) (ball x₀ r₆) :=
    hsc_raw.mono_const hKsc_le
  have hfd_hold : HolderOnWith (C_grad * S).toNNReal θnn (fderiv ℝ u_rep) (ball x₀ r₆) := by
    have hcomp := holderOnWith_clm_comp
      (innerSL ℝ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)) hgp2_hold
    have hnorm_in : ‖(innerSL ℝ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))‖₊ ≤ 1 := by
      rw [← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
        rw [innerSL_apply_norm, one_mul]
    have hcomp' := hcomp.mono_const (by
      calc ‖(innerSL ℝ : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ]
              (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ))‖₊ * (C_grad * S).toNNReal
          ≤ 1 * (C_grad * S).toNNReal := mul_le_mul_of_nonneg_right hnorm_in bot_le
        _ = (C_grad * S).toNNReal := one_mul _)
    refine holderOnWith_congr hcomp' fun y hy ↦ ?_
    rw [(hu_fderiv₄ y (hB₆B₄ hy)).fderiv, hg_eq_pt y hy]
  have hgrad_ae : W1p.gradient u =ᵐ[volume.restrict (ball x₀ r₆)]
      fun y ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm
        (fderiv ℝ u_rep y) := by
    have h1 := ae_restrict_of_ae_restrict_of_subset hB₆B₄
      (W1p.gradient_restrictL_ae hB₄B₂ u).symm
    have h2 := ae_restrict_of_ae_restrict_of_subset hB₆B₄
      (ae_eq_restrict_preciseRepresentative isOpen_ball (W1p.locallyIntegrableOn_gradient u₄))
    filter_upwards [h1, h2, ae_restrict_mem measurableSet_ball] with y h1y h2y hy
    rw [h1y, h2y, (hu_fderiv₄ y (hB₆B₄ hy)).fderiv, hg_eq_pt y hy]
    symm
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (m + 1)))).symm_apply_apply _
  refine ⟨u_rep, hu_cd1.mono hB₆B₄, ae_restrict_of_ae_restrict_of_subset hB₆B₄ hu_ae₄,
    hgrad_ae, fun y hy ↦ hu_rep_bd y (hB₆B₄ hy), fun y hy ↦ ?_, hfd_hold⟩
  exact (hfd_bd₄ y (hB₆B₄ hy)).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hS_nn)

end C1HolderBootstrap

/-! ### Evenness and Vanishing Normal Derivative for Reflected Representatives -/

section EvenRepresentative

/-- If a $C^1$ function $u_{\mathrm{rep}}$ on $B(0, r)$ agrees almost everywhere with an
a.e.-even function on $B(0, r)$, then $u_{\mathrm{rep}}$ is pointwise even on $B(0, r)$ and its
normal derivative $D u_{\mathrm{rep}}(y)(e_m)$ vanishes at every point $y \in B(0, r)$ with
$y_m = 0$. -/
theorem even_and_normalDeriv_zero_of_ae_even {m : ℕ} {r : ℝ}
    {u_val u_rep : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu_cd1 : ContDiffOn ℝ 1 u_rep (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r))
    (hae_eq : u_val =ᵐ[volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)] u_rep)
    (hae_even : u_val ∘ scrVertRefl m =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)] u_val) :
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      u_rep (scrVertRefl m y) = u_rep y) ∧
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      verticalCoord y = 0 → fderiv ℝ u_rep y (eLast m) = 0) := by
  have hpre : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r =
      scrVertRefl m ⁻¹' ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r := by
    ext y
    exact (mem_ball_vertReflect).symm
  have hmp : MeasurePreserving (scrVertRefl m)
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r))
      (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) := by
    conv_lhs => rw [hpre]
    exact (scr_mp_vertReflect m).restrict_preimage_emb
      (scrVertRefl m).toHomeomorph.measurableEmbedding _
  have hae_rep_even : u_rep ∘ scrVertRefl m =ᵐ[volume.restrict
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)] u_rep := by
    filter_upwards [hmp.quasiMeasurePreserving.ae hae_eq, hae_even, hae_eq] with y h1 h2 h3
    dsimp only [Function.comp_apply] at h1 h2 ⊢
    rw [← h1, h2, h3]
  have hcont_comp : ContinuousOn (u_rep ∘ scrVertRefl m)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) :=
    hu_cd1.continuousOn.comp (scrVertRefl m).continuous.continuousOn
      fun y hy ↦ (mem_ball_vertReflect).mpr hy
  have heven : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      u_rep (scrVertRefl m y) = u_rep y :=
    Measure.eqOn_open_of_ae_eq hae_rep_even isOpen_ball hcont_comp hu_cd1.continuousOn
  refine ⟨heven, fun y hy hy0 ↦ ?_⟩
  have hnhds : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∈ 𝓝 y := isOpen_ball.mem_nhds hy
  have hev : u_rep ∘ scrVertRefl m =ᶠ[𝓝 y] u_rep := by
    filter_upwards [hnhds] with z hz
    exact heven z hz
  have hfd_eq : fderiv ℝ (u_rep ∘ scrVertRefl m) y = fderiv ℝ u_rep y := hev.fderiv_eq
  have hdiff : DifferentiableAt ℝ u_rep y :=
    (hu_cd1.differentiableOn one_ne_zero).differentiableAt hnhds
  have hfix : scrVertRefl m y = y := vertReflect_eq_self_of_verticalCoord_zero hy0
  have hchain : HasFDerivAt (u_rep ∘ scrVertRefl m)
      ((fderiv ℝ u_rep y).comp (scrVertRefl m).toContinuousLinearMap) y := by
    have hd1 : HasFDerivAt u_rep (fderiv ℝ u_rep y) (scrVertRefl m y) := by
      rw [hfix]; exact hdiff.hasFDerivAt
    exact hd1.comp y (scrVertRefl m).toContinuousLinearMap.hasFDerivAt
  have hclm : (fderiv ℝ u_rep y).comp (scrVertRefl m).toContinuousLinearMap =
      fderiv ℝ u_rep y := hchain.fderiv.symm.trans hfd_eq
  have heval := congrArg (fun L ↦ L (eLast m)) hclm
  change fderiv ℝ u_rep y (scrVertRefl m (eLast m)) = fderiv ℝ u_rep y (eLast m) at heval
  rw [vertReflect_eLast, map_neg] at heval
  linarith

end EvenRepresentative

end TauCeti.PDE
