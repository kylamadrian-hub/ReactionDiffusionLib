/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.Condition947
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.HasW2pWeakDerivs
public import ReactionDiffusionLib.GilbargTrudinger.Ch09_StrongSolutions.StrongOp
public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Thm922
import ReactionDiffusionLib.GilbargTrudinger.Internal.Ch09.Cor921
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Gilbarg–Trudinger Corollary 9.24 (the interior Hölder estimate (9.62))

The proof of Theorem 8.22 (pp. 200–201), with Theorem 9.22 in place of Theorem 8.18. On
`B_r = B_r(y) ⊆ B₀` with a.e. bounds `m' ≤ u ≤ M'`, `ω = M' − m'`, one of `u − m' ≥ ω/2`,
`M' − u ≥ ω/2` holds on at least half of `B_{r/2}`; Theorem 9.22 (on `B₀`, ball `B_r`, radius
`r/2`), applied to `u − m'` or to `M' − u`, gives `u ≥ m' + δω − (r/2)κ` or
`u ≤ M' − δω + (r/2)κ` a.e. on `B_{r/2}`, with `κ = λ⁻¹‖f − cu‖_{n;B₀}` and `δ = δ(n, γ, K)`.
Theorem 9.22 is applied to the operator `aⁱʲDᵢⱼ + bⁱDᵢ` (`c` moved to the right side) with
right-hand side `±(f − cu)`. If `‖f − cu‖_{n;B₀} = ∞` (in particular if `f − cu` is not a.e.
strongly measurable on `B₀`, where Mathlib's `eLpNorm` is `∞`), (9.62) is trivial; otherwise
`f − cu ∈ Lⁿ(B₀)`. No measurability of the coefficients or of `f` is assumed.
Iterating over `r_j = R₀ 2^{−j}` gives `osc_{B_{r_j}} u ≤ θʲ(osc_{B₀} u + 2R₀κ)`,
`θ = max(1 − δ, 3/4)`, and `θʲ ≤ 2^α (R/R₀)^α` for `R₀ 2^{−j−1} < R`, `α = log_{1/2} θ`.

## Main statements

* `ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.gt_cor_9_24_proof`: the statement of
  `ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_24`.
-/

public section

namespace ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

open MeasureTheory Metric Set
open scoped ENNReal

variable {n : ℕ}

/-- If `v ≥ ω/2` on half of `B` and the weak Harnack inequality holds for `v` on `B` with
exponent `p`, constant `C₁` and error `k`, then `v ≥ 2^{−1/p}ω/(2C₁) − k` a.e. on `B`. -/
theorem ae_lower_of_half {B : Set (EuclideanSpace ℝ (Fin n))} (hB0 : volume B ≠ 0)
    (hBfin : volume B ≠ ∞) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hv : AEMeasurable v (volume.restrict B)) {p C₁ ω k : ℝ} (hp : 0 < p) (hC : 0 < C₁)
    (hω : 0 ≤ ω) (hk : 0 ≤ k)
    (hhalf : volume B / 2 ≤ volume.restrict B {x | ω / 2 ≤ v x})
    (hv0 : ∀ᵐ x ∂(volume.restrict B), 0 ≤ v x)
    (hWH : ∀ᵐ x' ∂(volume.restrict B),
      ((volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal (v z) ^ p) ^ p⁻¹ ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (v x') + ENNReal.ofReal k)) :
    ∀ᵐ x ∂(volume.restrict B), (2⁻¹ : ℝ) ^ p⁻¹ / 2 / C₁ * ω - k ≤ v x := by
  set X := ENNReal.ofReal (ω / 2) with hX
  have hint : X ^ p * (volume B / 2) ≤ ∫⁻ z in B, ENNReal.ofReal (v z) ^ p := by
    calc X ^ p * (volume B / 2)
        ≤ X ^ p * volume.restrict B {x | X ^ p ≤ ENNReal.ofReal (v x) ^ p} := by
          gcongr
          refine hhalf.trans (measure_mono fun x hx ↦ ?_)
          exact ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hp.le
      _ ≤ _ := mul_meas_ge_le_lintegral₀ (hv.ennreal_ofReal.pow_const p) _
  have heq : (volume B)⁻¹ * (X ^ p * (volume B / 2)) = X ^ p * 2⁻¹ := by
    rw [ENNReal.div_eq_inv_mul]
    calc (volume B)⁻¹ * (X ^ p * (2⁻¹ * volume B))
        = X ^ p * 2⁻¹ * ((volume B)⁻¹ * volume B) := by ring
      _ = X ^ p * 2⁻¹ := by rw [ENNReal.inv_mul_cancel hB0 hBfin, mul_one]
  have hlow : ENNReal.ofReal (ω / 2 * (2⁻¹ : ℝ) ^ p⁻¹) ≤
      ((volume B)⁻¹ * ∫⁻ z in B, ENNReal.ofReal (v z) ^ p) ^ p⁻¹ := by
    calc ENNReal.ofReal (ω / 2 * (2⁻¹ : ℝ) ^ p⁻¹) = (X ^ p * 2⁻¹) ^ p⁻¹ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_rpow_inv hp.ne',
            ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by positivity),
            ENNReal.ofReal_inv_of_pos two_pos]
          simp [hX]
      _ = ((volume B)⁻¹ * (X ^ p * (volume B / 2))) ^ p⁻¹ := by rw [heq]
      _ ≤ _ := by gcongr
  filter_upwards [hWH, hv0] with x hx hx0
  have h1 := hlow.trans hx
  rw [← ENNReal.ofReal_add hx0 hk, ← ENNReal.ofReal_mul hC.le] at h1
  have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h1
  have h3 : (2⁻¹ : ℝ) ^ p⁻¹ / 2 / C₁ * ω = ω / 2 * (2⁻¹ : ℝ) ^ p⁻¹ / C₁ := by ring
  rw [h3, sub_le_iff_le_add, div_le_iff₀ hC]
  linarith

/-- The oscillation iteration (Lemma 8.23 for `τ = 1/2`): one-step decay
`ω(r/2) ≤ θω(r) + (r/2)κ` with `θ ≥ 3/4` gives `ω(R₀2^{−j}) + 2R₀2^{−j}κ ≤ θʲ(ω(R₀) + 2R₀κ)`. -/
theorem iterate_osc {P : ℝ → ℝ → ℝ → Prop} {R₀ κ θ : ℝ} (hR₀ : 0 ≤ R₀) (hθ : 3 / 4 ≤ θ)
    (hκ : 0 ≤ κ)
    (hstep : ∀ j : ℕ, ∀ m' M', P (R₀ / 2 ^ j) m' M' → ∃ m'' M'', P (R₀ / 2 ^ (j + 1)) m'' M'' ∧
      M'' - m'' ≤ θ * (M' - m') + R₀ / 2 ^ (j + 1) * κ) {m M : ℝ} (h0 : P R₀ m M) :
    ∀ j : ℕ, ∃ m' M', P (R₀ / 2 ^ j) m' M' ∧
      M' - m' + 2 * (R₀ / 2 ^ j) * κ ≤ θ ^ j * (M - m + 2 * R₀ * κ) := by
  intro j
  induction j with
  | zero => exact ⟨m, M, by simpa using h0, by simp⟩
  | succ j ih =>
    obtain ⟨m', M', hP, hW⟩ := ih
    obtain ⟨m'', M'', hP', hW'⟩ := hstep j m' M' hP
    refine ⟨m'', M'', hP', ?_⟩
    have hr : R₀ / 2 ^ (j + 1) = R₀ / 2 ^ j / 2 := by rw [pow_succ, div_div]
    have hr0 : 0 ≤ R₀ / 2 ^ j * κ := by positivity
    have hθ0 : 0 ≤ θ := by linarith
    have h34 := mul_le_mul_of_nonneg_right hθ hr0
    calc M'' - m'' + 2 * (R₀ / 2 ^ (j + 1)) * κ
        ≤ θ * (M' - m') + 3 * (R₀ / 2 ^ (j + 1)) * κ := by linarith
      _ ≤ θ * (M' - m' + 2 * (R₀ / 2 ^ j) * κ) := by
          rw [hr]
          linarith
      _ ≤ θ * (θ ^ j * (M - m + 2 * R₀ * κ)) := mul_le_mul_of_nonneg_left hW hθ0
      _ = θ ^ (j + 1) * (M - m + 2 * R₀ * κ) := by ring

/-- `θʲ ≤ 2^α (R/R₀)^α` with `α = log_{1/2} θ`, if `R₀ 2^{−j−1} < R`. -/
theorem pow_le_two_rpow_mul_rpow {θ R R₀ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (hR : 0 < R)
    (hR₀ : 0 < R₀) {j : ℕ} (hj : R₀ / 2 ^ (j + 1) < R) :
    θ ^ j ≤ 2 ^ Real.logb (1 / 2) θ * (R / R₀) ^ Real.logb (1 / 2) θ := by
  set α := Real.logb (1 / 2) θ with hαdef
  have hα : 0 < α := Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hθ0 hθ1
  have hθα : θ = (1 / 2 : ℝ) ^ α := (Real.rpow_logb (by norm_num) (by norm_num) hθ0).symm
  have h1 : θ ^ j = ((1 / 2 : ℝ) ^ j) ^ α := by
    rw [hθα, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
      Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have hR₀' := hR₀.ne'
  have h2 : (1 / 2 : ℝ) ^ j ≤ 2 * (R / R₀) := by
    have hj' : R₀ < R * 2 ^ (j + 1) := (div_lt_iff₀ (by positivity)).1 hj
    have h3 : 1 ≤ 2 * R * 2 ^ j / R₀ := by
      rw [le_div_iff₀ hR₀, pow_succ] at *
      linarith
    calc (1 / 2 : ℝ) ^ j = 1 / 2 ^ j := by rw [one_div_pow]
      _ ≤ 2 * R * 2 ^ j / R₀ / 2 ^ j := by gcongr
      _ = 2 * (R / R₀) := by field_simp
  rw [h1, ← Real.mul_rpow (by norm_num) (by positivity)]
  exact Real.rpow_le_rpow (by positivity) h2 hα.le

/-- **Gilbarg–Trudinger Corollary 9.24** (p. 250), the statement of
`ReactionDiffusionLib.GilbargTrudinger.gt_cor_9_24`. -/
theorem gt_cor_9_24_proof {n : ℕ} (hn : 0 < n) (γ K : ℝ) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
        {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
        {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
        {c u f : EuclideanSpace ℝ (Fin n) → ℝ} {Du : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
        {D2u : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ} {lam ν R₀ R m M : ℝ}
        {y : EuclideanSpace ℝ (Fin n)},
        IsOpen Ω → Condition947 Ω a b c lam γ ν →
        HasW2pWeakDerivs Ω n u Du D2u →
        (∀ᵐ x ∂(volume.restrict Ω), strongOp a b c u Du D2u x = f x) →
        ball y R₀ ⊆ Ω → R ≤ R₀ → ν * R₀ ^ 2 ≤ K →
        (∀ᵐ x ∂(volume.restrict (ball y R₀)), m ≤ u x ∧ u x ≤ M) →
        ∀ᵐ x' ∂(volume.restrict (ball y R)), ∀ᵐ x ∂(volume.restrict (ball y R)),
          ENNReal.ofReal (u x - u x') ≤ ENNReal.ofReal (C * (R / R₀) ^ α) *
            (ENNReal.ofReal (M - m) + ENNReal.ofReal (R₀ / lam) *
              eLpNorm (fun z ↦ f z - c z * u z) n (volume.restrict (ball y R₀))) := by
  obtain ⟨p, C₁, hp, hC₁, H⟩ := gt_thm_9_22_proof hn γ K
  set δ : ℝ := (2⁻¹ : ℝ) ^ p⁻¹ / 2 / C₁ with hδdef
  have hδ : 0 < δ := by positivity
  set θ : ℝ := max (1 - δ) (3 / 4) with hθdef
  have hθ34 : 3 / 4 ≤ θ := le_max_right _ _
  have hθ1 : θ < 1 := max_lt (by linarith) (by norm_num)
  have hθ0 : 0 < θ := by linarith
  set α : ℝ := Real.logb (1 / 2) θ with hαdef
  have hα : 0 < α := Real.logb_pos_of_base_lt_one (by norm_num) (by norm_num) hθ0 hθ1
  refine ⟨2 ^ α * 2, α, by positivity, hα, ?_⟩
  intro Ω a b c u f Du D2u lam ν R₀ R m M y _ hcond hu hLu hB hRR₀ hK hmM
  rcases le_or_gt R 0 with hR | hR
  · simp [ball_eq_empty.2 hR]
  have hR₀ : 0 < R₀ := hR.trans_le hRR₀
  have hlam : 0 < lam := hcond.1
  have hyB : y ∈ ball y R₀ := mem_ball_self hR₀
  set G := eLpNorm (fun z ↦ f z - c z * u z) n (volume.restrict (ball y R₀)) with hGdef
  by_cases hG : G = ∞
  · refine Filter.Eventually.of_forall fun x' ↦ Filter.Eventually.of_forall fun x ↦ ?_
    have h1 : ENNReal.ofReal (R₀ / lam) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have h2 : ENNReal.ofReal ((2 ^ α * 2) * (R / R₀) ^ α) ≠ 0 :=
      (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [hG, ENNReal.mul_top h1, add_top, ENNReal.mul_top h2]
    exact le_top
  have hν : 0 ≤ ν := by
    obtain ⟨l, L, -, -, -, hb, -⟩ := hcond.2.2.2 y (hB hyB)
    exact (sq_nonneg _).trans hb
  have hcondB : Condition947 (ball y R₀) a b c lam γ ν := Condition947.mono hcond hB
  have hB₀fin : volume (ball y R₀) ≠ ∞ := measure_ball_lt_top.ne
  have hLuB : ∀ᵐ x ∂(volume.restrict (ball y R₀)), strongOp a b c u Du D2u x = f x :=
    ae_restrict_of_ae_restrict_of_subset hB hLu
  have hc0 : Condition947 (ball y R₀) a b (fun _ ↦ 0) lam γ ν := Condition947.zero_c hcondB
  set g : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ f z - c z * u z with hg
  have hGlt : G < ∞ := lt_top_iff_ne_top.2 hG
  have hmem₁ : MemLp g n (volume.restrict (ball y R₀)) := hGlt
  have hmem₂ : MemLp (fun z ↦ -g z) n (volume.restrict (ball y R₀)) := hmem₁.neg
  have hG₂ : eLpNorm (fun z ↦ -g z) n (volume.restrict (ball y R₀)) ≤ G := by
    rw [show (fun z ↦ -g z) = -g from rfl, eLpNorm_neg]
  have hle₁ : ∀ t : ℝ, ∀ᵐ x ∂(volume.restrict (ball y R₀)),
      strongOp a b (fun _ ↦ 0) (fun x ↦ u x - t) Du D2u x ≤ g x := fun t ↦ by
    filter_upwards [hLuB] with x hx
    refine le_of_eq ?_
    change _ = f x - c x * u x
    rw [← hx]
    simp only [strongOp]
    ring
  have hle₂ : ∀ t : ℝ, ∀ᵐ x ∂(volume.restrict (ball y R₀)),
      strongOp a b (fun _ ↦ 0) (fun x ↦ t - u x) (fun i x ↦ -Du i x) (fun i j x ↦ -D2u i j x) x ≤
        -g x := fun t ↦ by
    filter_upwards [hLuB] with x hx
    refine le_of_eq ?_
    change _ = -(f x - c x * u x)
    rw [← hx]
    simp only [strongOp, mul_neg, Finset.sum_neg_distrib]
    ring
  set κ : ℝ := G.toReal / lam with hκdef
  have hκ : 0 ≤ κ := by positivity
  have huB' : HasW2pWeakDerivs (ball y R₀) n u Du D2u := HasW2pWeakDerivs.mono' hu hB
  have hsub : ∀ t : ℝ, HasW2pWeakDerivs (ball y R₀) n (fun x ↦ u x - t) Du D2u := fun t ↦ by
    simpa [sub_eq_add_neg] using HasW2pWeakDerivs.add_const huB' hB₀fin (-t)
  have hsub' : ∀ t : ℝ, HasW2pWeakDerivs (ball y R₀) n (fun x ↦ t - u x)
      (fun i x ↦ -Du i x) (fun i j x ↦ -D2u i j x) := fun t ↦ by
    simpa [neg_add_eq_sub] using HasW2pWeakDerivs.add_const (HasW2pWeakDerivs.neg huB') hB₀fin t
  -- one application of Theorem 9.22
  have side : ∀ (v : EuclideanSpace ℝ (Fin n) → ℝ) (Dv : Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (D2v : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ)
      (h' : EuclideanSpace ℝ (Fin n) → ℝ),
      HasW2pWeakDerivs (ball y R₀) n v Dv D2v →
      (∀ᵐ x ∂(volume.restrict (ball y R₀)), strongOp a b (fun _ ↦ 0) v Dv D2v x ≤ h' x) →
      MemLp h' n (volume.restrict (ball y R₀)) →
      eLpNorm h' n (volume.restrict (ball y R₀)) ≤ G → ∀ r ω : ℝ, 0 < r → r ≤ R₀ → 0 ≤ ω →
      (∀ᵐ x ∂(volume.restrict (ball y r)), 0 ≤ v x) →
      volume (ball y (r / 2)) / 2 ≤ volume.restrict (ball y (r / 2)) {x | ω / 2 ≤ v x} →
      ∀ᵐ x ∂(volume.restrict (ball y (r / 2))), δ * ω - r / 2 * κ ≤ v x := by
    intro v Dv D2v h' hv hle' hmem' hG' r ω hr hrR hω hv0 hhalf
    have h2r : 2 * (r / 2) = r := by ring
    have hsubB : ball y (2 * (r / 2)) ⊆ ball y R₀ := by
      rw [h2r]
      exact ball_subset_ball hrR
    have hνK : ν * (r / 2) ^ 2 ≤ K := by
      have : (r / 2) ^ 2 ≤ R₀ ^ 2 := by gcongr; linarith
      exact (mul_le_mul_of_nonneg_left this hν).trans hK
    have hWH := H isOpen_ball hc0 hv hle' hmem' hsubB
      (by rw [h2r]; exact hv0) hνK
    have hsr : ball y (r / 2) ⊆ ball y R₀ := ball_subset_ball (by linarith)
    refine ae_lower_of_half (measure_ball_pos volume y (by positivity)).ne'
      measure_ball_lt_top.ne ?_ hp hC₁ hω (by positivity) hhalf ?_ ?_
    · exact (hv.2.1.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsr le_rfl)).aemeasurable
    · exact ae_restrict_of_ae_restrict_of_subset (ball_subset_ball (by linarith)) hv0
    · filter_upwards [hWH] with x' hx'
      refine hx'.trans ?_
      gcongr
      calc ENNReal.ofReal (r / 2 / lam) *
            eLpNorm h' n (volume.restrict (ball y (2 * (r / 2))))
          ≤ ENNReal.ofReal (r / 2 / lam) * G := by
            gcongr
            exact (eLpNorm_mono_measure _ (Measure.restrict_mono hsubB le_rfl)).trans hG'
        _ = ENNReal.ofReal (r / 2 * κ) := by
            rw [← ENNReal.ofReal_toReal hG, ← ENNReal.ofReal_mul (by positivity), hκdef]
            congr 1
            ring
  -- one step of the oscillation decay
  set P : ℝ → ℝ → ℝ → Prop := fun r m' M' ↦
    ∀ᵐ x ∂(volume.restrict (ball y r)), m' ≤ u x ∧ u x ≤ M' with hPdef
  have hstep : ∀ j : ℕ, ∀ m' M', P (R₀ / 2 ^ j) m' M' → ∃ m'' M'',
      P (R₀ / 2 ^ (j + 1)) m'' M'' ∧ M'' - m'' ≤ θ * (M' - m') + R₀ / 2 ^ (j + 1) * κ := by
    intro j m' M' hP
    set r := R₀ / 2 ^ j with hr
    have hr0 : 0 < r := by positivity
    have hrR : r ≤ R₀ := div_le_self hR₀.le (one_le_pow₀ (by norm_num))
    have hr2 : R₀ / 2 ^ (j + 1) = r / 2 := by rw [hr, pow_succ, div_div]
    rw [hr2]
    have hsub2 : ball y (r / 2) ⊆ ball y r := ball_subset_ball (by linarith)
    have hPr : ∀ᵐ x ∂(volume.restrict (ball y (r / 2))), m' ≤ u x ∧ u x ≤ M' :=
      ae_restrict_of_ae_restrict_of_subset hsub2 hP
    have hω : 0 ≤ M' - m' := by
      have : (ae (volume.restrict (ball y r))).NeBot :=
        ae_restrict_neBot.2 (measure_ball_pos volume y hr0).ne'
      obtain ⟨x, hx⟩ := hP.exists
      linarith [hx.1, hx.2]
    set ω := M' - m' with hωdef
    have hcover : volume (ball y (r / 2)) ≤
        volume.restrict (ball y (r / 2)) {x | ω / 2 ≤ u x - m'} +
          volume.restrict (ball y (r / 2)) {x | ω / 2 ≤ M' - u x} := by
      calc volume (ball y (r / 2)) = volume.restrict (ball y (r / 2)) univ := by
            rw [Measure.restrict_apply_univ]
        _ ≤ volume.restrict (ball y (r / 2))
              ({x | ω / 2 ≤ u x - m'} ∪ {x | ω / 2 ≤ M' - u x}) := by
            refine measure_mono_ae (Filter.Eventually.mono hPr fun x _ _ ↦ ?_)
            show x ∈ {x | ω / 2 ≤ u x - m'} ∪ {x | ω / 2 ≤ M' - u x}
            by_cases h : ω / 2 ≤ u x - m'
            · exact Or.inl h
            · exact Or.inr (show ω / 2 ≤ M' - u x by linarith)
        _ ≤ _ := measure_union_le _ _
    have hθω : (1 - δ) * ω ≤ θ * ω := mul_le_mul_of_nonneg_right (le_max_left _ _) hω
    by_cases hc1 : volume (ball y (r / 2)) / 2 ≤
        volume.restrict (ball y (r / 2)) {x | ω / 2 ≤ u x - m'}
    · have hlow := side (fun x ↦ u x - m') Du D2u g (hsub m') (hle₁ m') hmem₁ le_rfl r ω hr0 hrR
        hω (hP.mono fun x hx ↦ sub_nonneg.2 hx.1) hc1
      refine ⟨m' + δ * ω - r / 2 * κ, M', ?_, ?_⟩
      · filter_upwards [hPr, hlow] with x hx hx'
        exact ⟨by linarith, hx.2⟩
      · linarith
    · have hc2 : volume (ball y (r / 2)) / 2 ≤
          volume.restrict (ball y (r / 2)) {x | ω / 2 ≤ M' - u x} := by
        by_contra hc2
        push Not at hc1 hc2
        have := ENNReal.add_lt_add hc1 hc2
        rw [ENNReal.add_halves] at this
        exact lt_irrefl _ (hcover.trans_lt this)
      have hlow := side (fun x ↦ M' - u x) (fun i x ↦ -Du i x) (fun i j x ↦ -D2u i j x)
        (fun z ↦ -g z) (hsub' M') (hle₂ M') hmem₂ hG₂ r ω hr0 hrR hω
        (hP.mono fun x hx ↦ sub_nonneg.2 hx.2) hc2
      refine ⟨m', M' - δ * ω + r / 2 * κ, ?_, ?_⟩
      · filter_upwards [hPr, hlow] with x hx hx'
        exact ⟨hx.1, by linarith⟩
      · linarith
  -- iteration and choice of `j`
  have hiter := iterate_osc (P := P) hR₀.le hθ34 hκ hstep hmM
  obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near ((one_le_div hR).2 hRR₀) (by norm_num : (1 : ℝ) < 2)
  have hRj : R ≤ R₀ / 2 ^ j := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact (le_div_iff₀ hR).1 hj1
  have hRj' : R₀ / 2 ^ (j + 1) < R := by
    rw [div_lt_iff₀ (by positivity), mul_comm]
    exact (div_lt_iff₀ hR).1 hj2
  obtain ⟨mj, Mj, hPj, hWj⟩ := hiter j
  have hPR : ∀ᵐ x ∂(volume.restrict (ball y R)), mj ≤ u x ∧ u x ≤ Mj :=
    ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hRj) hPj
  have hMm : 0 ≤ M - m := by
    have : (ae (volume.restrict (ball y R₀))).NeBot :=
      ae_restrict_neBot.2 (measure_ball_pos volume y hR₀).ne'
    obtain ⟨x, hx⟩ := hmM.exists
    linarith [hx.1, hx.2]
  have hθj := pow_le_two_rpow_mul_rpow hθ0 hθ1 hR hR₀ hRj'
  rw [← hαdef] at hθj
  have hA : 0 ≤ 2 ^ α * (R / R₀) ^ α := by positivity
  have hRκ : R₀ * κ = R₀ / lam * G.toReal := by rw [hκdef]; ring
  have hbound : Mj - mj ≤ (2 ^ α * 2) * (R / R₀) ^ α * ((M - m) + R₀ / lam * G.toReal) := by
    have h1 : 0 ≤ 2 * (R₀ / 2 ^ j) * κ := by positivity
    have h2 : θ ^ j * (M - m + 2 * R₀ * κ) ≤
        2 ^ α * (R / R₀) ^ α * (M - m + 2 * R₀ * κ) :=
      mul_le_mul_of_nonneg_right hθj (by positivity)
    have h3 : 2 ^ α * (R / R₀) ^ α * (M - m + 2 * R₀ * κ) ≤
        2 ^ α * (R / R₀) ^ α * (2 * (M - m + R₀ * κ)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) hA
    rw [← hRκ]
    nlinarith
  filter_upwards [hPR] with x' hx'
  filter_upwards [hPR] with x hx
  have hreal : u x - u x' ≤ (2 ^ α * 2) * (R / R₀) ^ α * ((M - m) + R₀ / lam * G.toReal) := by
    linarith [hx.2, hx'.1]
  calc ENNReal.ofReal (u x - u x')
      ≤ ENNReal.ofReal ((2 ^ α * 2) * (R / R₀) ^ α * ((M - m) + R₀ / lam * G.toReal)) :=
        ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((2 ^ α * 2) * (R / R₀) ^ α) *
          (ENNReal.ofReal (M - m) + ENNReal.ofReal (R₀ / lam) * G) := by
        rw [ENNReal.ofReal_mul (p := (2 ^ α * 2) * (R / R₀) ^ α) (by positivity),
          ENNReal.ofReal_add hMm (by positivity),
          ENNReal.ofReal_mul (p := R₀ / lam) (by positivity), ENNReal.ofReal_toReal hG]

end ReactionDiffusionLib.GilbargTrudinger.Internal.GT98

end
