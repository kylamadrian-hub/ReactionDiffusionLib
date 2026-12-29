/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.ExpansionTop
public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.DensityPositivity
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Nonnegative supersolutions and parabolic rescaling (internal)

Tools for the Krylov–Safonov measure decay towards Lam–Lou, Theorem 1.2.5:

* `KSSuper lam Λ U u`: `u ≥ 0` is a continuous strong supersolution `L₀ u ≥ 0` of
  `L₀ = ∂_t − aⁱʲ D_{ij} − bⁱ D_i` in the open set `U`, with `λ`-elliptic coefficients bounded
  by `Λ`;
* `volume_preimage_pscale`: the parabolic rescaling `(y, s) ↦ (x₀ + ρ y, τ + ρ² s)` multiplies
  Lebesgue measure by `ρ^{n+2}`;
* `le_of_ae_le_open`, `le_top_of_ae_le`: a.e. lower bounds of continuous functions hold
  everywhere on open sets and on the top of cylinders;
* `density_positivity_ks` and `expansion_ks`: Chen, Ch. 7, Lemmas 3.1 and 3.2 in this setting.

## References

* Y.-Z. Chen, *Second Order Parabolic Partial Differential Equations* (in Chinese), Peking
  University Press, 2003, Ch. 7, Lemmas 3.1, 3.2, pp. 164–165.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter TauCeti Metric ReactionDiffusionLib.ParabolicEmbedding
open scoped ENNReal Topology

variable {n : ℕ}

local notation "𝔼" => EuclideanSpace ℝ (Fin n)

/-- Multiplying a `W^{2,1}_p` function by a real constant. -/
theorem isW21pSobolev_const_mul {p : ℝ} {Q : Set (𝔼 × ℝ)} (c : ℝ) {u ut : 𝔼 × ℝ → ℝ}
    {ux : Fin n → 𝔼 × ℝ → ℝ} {uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ}
    (hW : IsW21pSobolev p Q (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
      (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ))) :
    IsW21pSobolev p Q (fun X => ((c * u X : ℝ) : ℂ)) (fun X => ((c * ut X : ℝ) : ℂ))
      (fun i X => ((c * ux i X : ℝ) : ℂ)) (fun i j X => ((c * uxx i j X : ℝ) : ℂ)) := by
  obtain ⟨hu1, hu2, hu3, hu4, hd1, hd2, hd3⟩ := hW
  have e : ∀ g : 𝔼 × ℝ → ℝ, (fun X => ((c * g X : ℝ) : ℂ)) = (c : ℂ) • fun X => (g X : ℂ) := by
    intro g; funext X; simp
  refine ⟨?_, fun i => ?_, fun i k => ?_, ?_, fun i => ?_, fun i k => ?_, ?_⟩
  · rw [e]; exact hu1.const_smul _
  · beta_reduce; rw [e]; exact (hu2 i).const_smul _
  · beta_reduce; rw [e]; exact (hu3 i k).const_smul _
  · rw [e]; exact hu4.const_smul _
  · beta_reduce; rw [e, e]; exact (hd1 i).const_smul _
  · beta_reduce; rw [e, e]; exact (hd2 i k).const_smul _
  · rw [e, e]; exact hd3.const_smul _

/-- `u ≥ 0` is a continuous strong supersolution `L₀ u ≥ 0` in the open set `U`, for
`L₀ = ∂_t − aⁱʲ D_{ij} − bⁱ D_i` with `λ`-elliptic coefficients bounded by `Λ`. -/
@[expose] def KSSuper (lam Λ : ℝ) (U : Set (𝔼 × ℝ)) (u : 𝔼 × ℝ → ℝ) : Prop :=
  IsOpen U ∧ ContinuousOn u U ∧ (∀ X ∈ U, 0 ≤ u X) ∧
    ∃ (a : 𝔼 × ℝ → Matrix (Fin n) (Fin n) ℝ) (b : 𝔼 × ℝ → 𝔼) (ut : 𝔼 × ℝ → ℝ)
      (ux : Fin n → 𝔼 × ℝ → ℝ) (uxx : Fin n → Fin n → 𝔼 × ℝ → ℝ),
      (∀ X ∈ U, ∀ ξ : 𝔼, lam * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, a X i k * ξ i * ξ k) ∧
      (∀ X ∈ U, (∀ i k, |a X i k| ≤ Λ) ∧ ‖b X‖ ≤ Λ) ∧
      (∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict U)) ∧
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict U)) ∧
      IsW21pSobolev ((n : ℝ) + 1) U (fun X => (u X : ℂ)) (fun X => (ut X : ℂ))
        (fun i X => (ux i X : ℂ)) (fun i j X => (uxx i j X : ℂ)) ∧
      ∀ᵐ X ∂(volume.restrict U),
        0 ≤ ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X

theorem KSSuper.mono {lam Λ : ℝ} {U V : Set (𝔼 × ℝ)} {u : 𝔼 × ℝ → ℝ} (h : KSSuper lam Λ U u)
    (hV : IsOpen V) (hVU : V ⊆ U) : KSSuper lam Λ V u := by
  obtain ⟨-, hc, hp, a, b, ut, ux, uxx, hell, hbd, ham, hbm, hW, hsup⟩ := h
  have hres : volume.restrict V ≤ volume.restrict U := Measure.restrict_mono hVU le_rfl
  exact ⟨hV, hc.mono hVU, fun X hX => hp X (hVU hX), a, b, ut, ux, uxx,
    fun X hX => hell X (hVU hX), fun X hX => hbd X (hVU hX),
    fun i k => (ham i k).mono_measure hres, fun i => (hbm i).mono_measure hres,
    isW21pSobolev_mono hVU hW, ae_restrict_of_ae_restrict_of_subset hVU hsup⟩

/-! ### A.e. bounds of continuous functions -/

/-- An a.e. lower bound of a continuous function on an open set holds everywhere there. -/
theorem le_of_ae_le_open {O : Set (𝔼 × ℝ)} (hO : IsOpen O) {u : 𝔼 × ℝ → ℝ} {K : ℝ}
    (hc : ContinuousOn u O) (h : ∀ᵐ X ∂(volume.restrict O), K ≤ u X) : ∀ X ∈ O, K ≤ u X := by
  intro X hX
  by_contra hlt
  push Not at hlt
  have hW : IsOpen (O ∩ u ⁻¹' Iio K) := hc.isOpen_inter_preimage hO isOpen_Iio
  have hpos : 0 < volume (O ∩ u ⁻¹' Iio K) := hW.measure_pos volume ⟨X, hX, hlt⟩
  have h0 : volume.restrict O {Y | ¬ K ≤ u Y} = 0 := by
    rw [← ae_iff]; exact h
  rw [Measure.restrict_apply' hO.measurableSet] at h0
  have hsub : O ∩ u ⁻¹' Iio K ⊆ {Y | ¬ K ≤ u Y} ∩ O := fun Y hY =>
    ⟨not_le.mpr hY.2, hY.1⟩
  exact (measure_mono hsub).trans_eq h0 |>.not_gt hpos

/-- An a.e. lower bound of a continuous function on `B × (s, t]` holds on `B × {t}`. -/
theorem le_top_of_ae_le {U : Set (𝔼 × ℝ)} {u : 𝔼 × ℝ → ℝ} (hc : ContinuousOn u U) {x₀ : 𝔼}
    {r s t K : ℝ} (hst : s < t) (hsub : ball x₀ r ×ˢ Ioc s t ⊆ U)
    (h : ∀ᵐ X ∂(volume.restrict (ball x₀ r ×ˢ Ioc s t)), K ≤ u X) :
    ∀ y ∈ ball x₀ r, K ≤ u (y, t) := by
  intro y hy
  set O : Set (𝔼 × ℝ) := ball x₀ r ×ˢ Ioo s t with hOdef
  have hOo : IsOpen O := isOpen_ball.prod isOpen_Ioo
  have hOs : O ⊆ ball x₀ r ×ˢ Ioc s t := prod_mono subset_rfl Ioo_subset_Ioc_self
  have hO := le_of_ae_le_open hOo (hc.mono (hOs.trans hsub))
    (ae_restrict_of_ae_restrict_of_subset hOs h)
  have hcl : (y, t) ∈ closure O := by
    rw [hOdef, closure_prod_eq, closure_Ioo hst.ne]
    exact ⟨subset_closure hy, hst.le, le_rfl⟩
  have hyt : (y, t) ∈ U := hsub ⟨hy, hst, le_rfl⟩
  exact ContinuousWithinAt.closure_le hcl continuousWithinAt_const
    ((hc _ hyt).mono (hOs.trans hsub)) hO

/-! ### Parabolic rescaling -/

/-- The parabolic rescaling `(y, s) ↦ (x₀ + ρ y, τ + ρ² s)`. -/
@[expose] def pscale (x₀ : 𝔼) (τ ρ : ℝ) (Y : 𝔼 × ℝ) : 𝔼 × ℝ :=
  (x₀ + ρ • Y.1, τ + ρ ^ 2 * Y.2)

theorem continuous_pscale (x₀ : 𝔼) (τ ρ : ℝ) : Continuous (pscale x₀ τ ρ) := by
  unfold pscale; fun_prop

/-- The linear part of `pscale`. -/
@[expose] def pscaleLin (ρ : ℝ) : (𝔼 × ℝ) →ₗ[ℝ] (𝔼 × ℝ) :=
  LinearMap.prodMap (ρ • LinearMap.id) ((ρ ^ 2) • LinearMap.id)

theorem det_pscaleLin (ρ : ℝ) :
    LinearMap.det (pscaleLin (n := n) ρ) = ρ ^ (n + 2) := by
  rw [pscaleLin, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_smul,
    LinearMap.det_id, LinearMap.det_id, finrank_euclideanSpace_fin, Module.finrank_self]
  ring

/-- **Parabolic rescaling multiplies Lebesgue measure by `ρ^{n+2}`.** -/
theorem volume_preimage_pscale (x₀ : 𝔼) (τ : ℝ) {ρ : ℝ} (hρ : 0 < ρ) (B : Set (𝔼 × ℝ)) :
    volume (pscale x₀ τ ρ ⁻¹' B) = ENNReal.ofReal ((ρ ^ (n + 2))⁻¹) * volume B := by
  have hdet : LinearMap.det (pscaleLin (n := n) ρ) ≠ 0 := by
    rw [det_pscaleLin]; positivity
  have e : pscale x₀ τ ρ ⁻¹' B = pscaleLin ρ ⁻¹' ((fun Y => (x₀, τ) + Y) ⁻¹' B) := by
    ext Y; simp [pscale, pscaleLin]
  rw [e, Measure.addHaar_preimage_linearMap _ hdet, measure_preimage_add, det_pscaleLin,
    abs_of_pos (by positivity)]

/-! ### Chen's Lemmas 3.1 and 3.2 for `KSSuper` -/

/-- **Positivity from a large density** at level `ℓ`, pointwise on the top slice. -/
theorem density_positivity_ks (hn : 0 < n) {lam Λ R₀ r' : ℝ} (hlam : 0 < lam) (hR₀ : 0 < R₀)
    (hr0 : 0 < r') (hr1 : r' < 1) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ (R t₁ ℓ : ℝ) (x₀ : 𝔼) (U Q : Set (𝔼 × ℝ)) (u : 𝔼 × ℝ → ℝ),
      KSSuper lam Λ U u → 0 < R → R ≤ R₀ → 0 < ℓ → IsOpen Q → Q ⊆ U → volume Q ≠ ⊤ →
      closedBall x₀ R ×ˢ Icc t₁ (t₁ + R ^ 2) ⊆ Q →
      volume (Q ∩ {X | u X < ℓ}) ≤ ENNReal.ofReal (μ * R ^ (n + 2)) →
      ∀ y ∈ ball x₀ (r' * R), ℓ / 2 ≤ u (y, t₁ + R ^ 2) := by
  obtain ⟨μ, hμ, hdp⟩ := density_positivity (Λ := Λ) hn hlam hR₀ 0 hr0 hr1
  refine ⟨μ, hμ, ?_⟩
  intro R t₁ ℓ x₀ U Q u hU hR hRR₀ hℓ hQ hQU hQfin hcyl hdens
  have hV := hU.mono hQ hQU
  obtain ⟨-, hc, hp, a, b, ut, ux, uxx, hell, hbd, ham, hbm, hW, hsup⟩ := hV
  have hW' := isW21pSobolev_const_mul ℓ⁻¹ hW
  have hsup' : ∀ᵐ X ∂(volume.restrict Q), 0 ≤ ℓ⁻¹ * ut X -
      ∑ i, ∑ l, a X i l * (ℓ⁻¹ * uxx i l X) - ∑ i, b X i * (ℓ⁻¹ * ux i X) := by
    filter_upwards [hsup] with X hX
    have e : ℓ⁻¹ * ut X - ∑ i, ∑ l, a X i l * (ℓ⁻¹ * uxx i l X) -
        ∑ i, b X i * (ℓ⁻¹ * ux i X) =
        ℓ⁻¹ * (ut X - ∑ i, ∑ l, a X i l * uxx i l X - ∑ i, b X i * ux i X) := by
      simp only [mul_sub, Finset.mul_sum]
      have e1 : ∑ i, ∑ l, a X i l * (ℓ⁻¹ * uxx i l X) = ∑ i, ∑ l, ℓ⁻¹ * (a X i l * uxx i l X) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      have e2 : ∑ i, b X i * (ℓ⁻¹ * ux i X) = ∑ i, ℓ⁻¹ * (b X i * ux i X) :=
        Finset.sum_congr rfl fun i _ => by ring
      rw [e1, e2]
    rw [e]; exact mul_nonneg (inv_nonneg.mpr hℓ.le) hX
  have hdens' : volume.restrict Q {X | ℓ⁻¹ * u X < 1} ≤ ENNReal.ofReal (μ * R ^ (n + 2)) := by
    rw [Measure.restrict_apply' hQ.measurableSet]
    refine (measure_mono fun X hX => ?_).trans hdens
    refine ⟨hX.2, ?_⟩
    have h1 : ℓ⁻¹ * u X < 1 := hX.1
    change u X < ℓ
    rwa [inv_mul_lt_iff₀ hℓ, mul_one] at h1
  have hae := hdp R t₁ x₀ Q a b (fun X => ℓ⁻¹ * u X) (fun X => ℓ⁻¹ * ut X)
    (fun i X => ℓ⁻¹ * ux i X) (fun i j X => ℓ⁻¹ * uxx i j X) hR hRR₀ hQ hQfin hcyl hell hbd ham
    hbm hW' hsup' (fun X hX => mul_nonneg (inv_nonneg.mpr hℓ.le) (hp X hX)) hdens'
  have hR2 : t₁ + R ^ 2 - (r' * R) ^ 2 < t₁ + R ^ 2 := by
    have : 0 < (r' * R) ^ 2 := by positivity
    linarith
  have hsubQ : ball x₀ (r' * R) ×ˢ Ioc (t₁ + R ^ 2 - (r' * R) ^ 2) (t₁ + R ^ 2) ⊆ Q := by
    intro X hX
    refine hcyl ⟨?_, ?_, hX.2.2⟩
    · have h1 := mem_ball.mp hX.1
      have : r' * R ≤ R := by nlinarith
      exact mem_closedBall.mpr (by linarith)
    · have h1 := hX.2.1
      have : (r' * R) ^ 2 ≤ R ^ 2 := by
        have : r' * R ≤ R := by nlinarith
        exact pow_le_pow_left₀ (by positivity) this 2
      linarith
  have hae' : ∀ᵐ X ∂(volume.restrict
      (ball x₀ (r' * R) ×ˢ Ioc (t₁ + R ^ 2 - (r' * R) ^ 2) (t₁ + R ^ 2))), ℓ / 2 ≤ u X := by
    filter_upwards [hae] with X hX
    have : ℓ * (1 / 2) ≤ ℓ * (ℓ⁻¹ * u X) := mul_le_mul_of_nonneg_left hX hℓ.le
    rw [← mul_assoc, mul_inv_cancel₀ hℓ.ne', one_mul] at this
    linarith
  exact le_top_of_ae_le hc hR2 hsubQ hae'

/-- **Expansion of positivity** (Chen, Ch. 7, Lemma 3.2) for `KSSuper`, up to a given time. -/
theorem expansion_ks (hn : 0 < n) {lam Λ R₀ ε : ℝ} (hlam : 0 < lam) (hΛ : 0 ≤ Λ)
    (hR₀ : 0 < R₀) (hε : 0 < ε) (hε1 : ε ^ 2 < 1 / 2) :
    ∃ N : ℝ, 0 < N ∧ ∃ γ : ℝ, 0 < γ ∧ ∀ (R t₀ t₂ t₃ k : ℝ) (x₀ : 𝔼) (U : Set (𝔼 × ℝ))
      (u : 𝔼 × ℝ → ℝ), KSSuper lam Λ U u →
      0 < R → R ≤ R₀ → 0 ≤ k → t₀ < t₂ → t₂ ≤ t₀ + R ^ 2 * (1 - ε ^ 2) / N →
      t₂ < t₃ → t₃ ≤ t₀ + R ^ 2 * (2 - ε ^ 2) / N →
      ball x₀ (2 * R) ×ˢ Ioo (t₀ - ε ^ 2 * R ^ 2 / (2 * N)) t₃ ⊆ U →
      (∀ x ∈ ball x₀ (ε * R), k ≤ u (x, t₀)) →
      ∀ x ∈ closedBall x₀ (R / 2),
        ∀ t ∈ Icc (t₀ + R ^ 2 * (1 / 2 - ε ^ 2) / N) t₂, γ * k ≤ u (x, t) := by
  obtain ⟨N, hN, γ, hγ, hexp⟩ := expansion_of_positivity_top hn hlam hΛ hR₀ hε hε1
  refine ⟨N, hN, γ, hγ, ?_⟩
  intro R t₀ t₂ t₃ k x₀ U u hU hR hRR₀ hk h02 h2 h23 h3 hsub hk0
  obtain ⟨hUo, hc, hp, a, b, ut, ux, uxx, hell, hbd, ham, hbm, hW, hsup⟩ := hU
  exact hexp R t₀ t₂ t₃ k x₀ U a b u ut ux uxx hR hRR₀ hk hUo h02 h2 h23 h3 hsub hell hbd ham
    hbm hW hsup hc hp hk0

end ReactionDiffusionLib.LamLou.Internal.Ch01KS
