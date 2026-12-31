/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Bridge

/-!
# Simplicity and uniqueness from a positive periodic eigenfunction (internal)

Items 1 and 4 of Lam–Lou, Theorem 2.1.1, given a periodic eigenfunction `φ₁ > 0` on `Ω̄_T`
for `λ₁`, from the comparison principle and strong positivity of class solutions
(`IsEvolSol`) of the homogeneous problem. With `v = e^{−λ₁ t} φ₁`
(so `v(·, T) = e^{−λ₁ T} v(·, 0)`):

* `geom_simple`: a real eigenfunction `φ` for `λ₁` is `k φ₁`, `k = max φ(·, 0)/φ₁(·, 0)` (else
  `k v − e^{−λ₁ t} φ` is a nonnegative nontrivial class solution vanishing at a point at `t = T`);
* `alg_simple`: `ψ_t + L ψ = λ₁ ψ + φ₁` has no periodic solution (`W = e^{−λ₁ t} ψ − t v` is a
  class solution; with `s = max (−ψ(·, 0)/φ₁(·, 0))`, `W + s v ≥ 0` at `t = 0` but `< 0` at
  `(x₀, T)`);
* `eq_of_nonneg`: an eigenvalue `μ ∈ ℝ` with a nonnegative nontrivial eigenfunction is `λ₁`
  (`rate_le` twice: comparison of the growth rates `e^{−μT}` and `e^{−λ₁T}`).

The class hypotheses are abstract: `H : EvolHyp …` (maximum principle) and `hpos` (strong
positivity of class solutions), both available from the hypotheses of Theorem 2.1.1
(`exists_evolSetting`, `exists_posHyp`).
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology ReactionDiffusionLib.LamLou.Internal.Ch02Evol
open scoped ContDiff

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- A maximiser of `f / g` (`g > 0`) on a compact nonempty set. -/
theorem exists_ratio_max {E : Type*} [TopologicalSpace E] {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {f g : E → ℝ} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hpos : ∀ x ∈ K, 0 < g x) : ∃ x₀ ∈ K, ∀ x ∈ K, f x ≤ f x₀ / g x₀ * g x := by
  obtain ⟨x₀, hx₀, hmax⟩ := hK.exists_isMaxOn hne (hf.div hg fun x hx => (hpos x hx).ne')
  refine ⟨x₀, hx₀, fun x hx => ?_⟩
  exact (div_le_iff₀ (hpos x hx)).1 (isMaxOn_iff.1 hmax x hx)

/-- Periodicity `u(x, 0) = u(x, T)` extends from `Ω` to `Ω̄` for continuous `u`. -/
theorem periodic_closure {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hT : 0 ≤ T)
    (hc : ContinuousOn u (closure Ω ×ˢ Icc 0 T)) (h : ∀ x ∈ Ω, u (x, 0) = u (x, T)) :
    ∀ x ∈ closure Ω, u (x, 0) = u (x, T) := by
  have h0 : ContinuousOn (fun x => u (x, 0)) (closure Ω) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, le_rfl, hT⟩
  have hT' : ContinuousOn (fun x => u (x, T)) (closure Ω) :=
    hc.comp (continuous_id.prodMk continuous_const).continuousOn fun x hx => ⟨hx, hT, le_rfl⟩
  exact fun x hx => EqOn.of_subset_closure h h0 hT' subset_closure subset_rfl hx

theorem hasDerivAt_exp_neg_mul (μ t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-μ * t)) (-μ * Real.exp (-μ * t)) t := by
  have h := ((hasDerivAt_id t).const_mul (-μ)).exp
  simpa [mul_comm] using h

theorem contDiff_exp_neg_mul (μ : ℝ) : ContDiff ℝ ∞ (fun t : ℝ => Real.exp (-μ * t)) :=
  Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)

variable {pt : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {p0t : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Eigenfunctions give class solutions**: `e^{−μ t} φ`. -/
theorem isEvolSol_exp
    (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = p X ∧ p0t X = p0 X) {μ : ℝ}
    {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ (fun X => μ * φ X)) :
    IsEvolSol Ω (symmT a) b pt c p0t 0 T (fun X => Real.exp (-μ * X.2) * φ X) := by
  have h := isEvolSol_timeComb hpt hφ hφ (contDiff_exp_neg_mul μ)
    (contDiff_const (c := (0 : ℝ))) fun X _ => by
      simp only [(hasDerivAt_exp_neg_mul μ X.2).deriv, deriv_const]
      ring
  simpa using h

/-- **Generalised eigenfunctions give class solutions**: `e^{−λ t} ψ − t e^{−λ t} φ`. -/
theorem isEvolSol_gen
    (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = p X ∧ p0t X = p0 X) {μ : ℝ}
    {φ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ (fun X => μ * φ X))
    (hψ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 ψ
      (fun X => μ * ψ X + φ X)) :
    IsEvolSol Ω (symmT a) b pt c p0t 0 T
      (fun X => Real.exp (-μ * X.2) * ψ X + -X.2 * Real.exp (-μ * X.2) * φ X) := by
  have hd : ∀ t, HasDerivAt (fun t : ℝ => -t * Real.exp (-μ * t))
      (-1 * Real.exp (-μ * t) + -t * (-μ * Real.exp (-μ * t))) t := fun t =>
    ((hasDerivAt_id t).neg).mul (hasDerivAt_exp_neg_mul μ t)
  have hm₂ : ContDiff ℝ ∞ (fun t : ℝ => -t * Real.exp (-μ * t)) :=
    contDiff_id.neg.mul (contDiff_exp_neg_mul μ)
  exact isEvolSol_timeComb hpt hψ hφ (contDiff_exp_neg_mul μ) hm₂ fun X _ => by
    simp only [(hasDerivAt_exp_neg_mul μ X.2).deriv, (hd X.2).deriv]
    ring

variable {lam Λ k : ℝ}

/-- Continuity of the initial value of a class solution. -/
theorem continuousOn_init_of_isEvolSol {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hT : 0 ≤ T) (hu : IsEvolSol Ω a b pt c p0t 0 T u) :
    ContinuousOn (fun x => u (x, 0)) (closure Ω) :=
  hu.cont.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, le_rfl, hT⟩

/-- **Comparison of growth rates.** Class solutions `w₁ ≥ 0`, `w₁ ≢ 0` and `w₂ > 0` at `t = 0`
with `w_i(·, T) = r_i w_i(·, 0)` have `r₁ ≤ r₂`. -/
theorem rate_le (H : EvolHyp Ω lam Λ k a b pt c p0t) (hT : 0 < T) (hK : IsCompact (closure Ω))
    {w₁ w₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (h₁ : IsEvolSol Ω a b pt c p0t 0 T w₁)
    (h₂ : IsEvolSol Ω a b pt c p0t 0 T w₂) {r₁ r₂ : ℝ}
    (hr₁ : ∀ x ∈ closure Ω, w₁ (x, T) = r₁ * w₁ (x, 0))
    (hr₂ : ∀ x ∈ closure Ω, w₂ (x, T) = r₂ * w₂ (x, 0))
    (hpos₂ : ∀ x ∈ closure Ω, 0 < w₂ (x, 0)) (hne₁ : ∃ x ∈ closure Ω, 0 < w₁ (x, 0)) :
    r₁ ≤ r₂ := by
  obtain ⟨x₁, hx₁, hpos₁⟩ := hne₁
  obtain ⟨x₀, hx₀, hmax⟩ := exists_ratio_max hK ⟨x₁, hx₁⟩
    (continuousOn_init_of_isEvolSol hT.le h₁) (continuousOn_init_of_isEvolSol hT.le h₂) hpos₂
  set κ := w₁ (x₀, 0) / w₂ (x₀, 0) with hκ
  have hg₀ := hpos₂ x₀ hx₀
  have hκpos : 0 < κ := by
    have := hmax x₁ hx₁
    by_contra hle
    push Not at hle
    nlinarith [hpos₂ x₁ hx₁]
  have hz := h₂.comb κ h₁
  have hz0 := hz.nonneg H (fun x hx => by have := hmax x hx; linarith) x₀ hx₀ T
    ⟨hT.le, le_rfl⟩
  simp only [hr₁ x₀ hx₀, hr₂ x₀ hx₀] at hz0
  have he : w₁ (x₀, 0) = κ * w₂ (x₀, 0) := by rw [hκ, div_mul_cancel₀ _ hg₀.ne']
  rw [he] at hz0
  have : 0 ≤ (κ * w₂ (x₀, 0)) * (r₂ - r₁) := by linarith
  have hkw : 0 < κ * w₂ (x₀, 0) := mul_pos hκpos hg₀
  nlinarith

section Items

variable (hT : 0 < T) (hK : IsCompact (closure Ω))
  (hne : (closure Ω).Nonempty)
  (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = p X ∧ p0t X = p0 X)
  (H : EvolHyp Ω lam Λ k (symmT a) b pt c p0t)
  (hpos : ∀ u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ, IsEvolSol Ω (symmT a) b pt c p0t 0 T u →
    (∀ x ∈ closure Ω, 0 ≤ u (x, 0)) → (∃ x ∈ closure Ω, u (x, 0) ≠ 0) →
    ∀ x ∈ closure Ω, ∀ t ∈ Ioc 0 T, 0 < u (x, t))
  {lam1 : ℝ} {φ1 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
  (hφ1 : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ1 (fun X => lam1 * φ1 X))
  (hφ1pos : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 < φ1 X)
include hT hK hne hpt H hφ1 hφ1pos

include hpos in
/-- **Geometric simplicity.** -/
theorem geom_simple {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ (fun X => lam1 * φ X)) :
    ∃ κ : ℝ, ∀ X ∈ closure Ω ×ˢ Icc 0 T, φ X = κ * φ1 X := by
  have hv := isEvolSol_exp hpt (p0t := p0t) hφ1
  have hw := isEvolSol_exp hpt (p0t := p0t) hφ
  have hg : ∀ x ∈ closure Ω, 0 < φ1 (x, 0) := fun x hx => hφ1pos (x, 0) ⟨hx, le_rfl, hT.le⟩
  have hfc : ContinuousOn (fun x => φ (x, 0)) (closure Ω) :=
    hφ.2.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, hT.le⟩
  have hgc : ContinuousOn (fun x => φ1 (x, 0)) (closure Ω) :=
    hφ1.2.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, hT.le⟩
  obtain ⟨x₀, hx₀, hmax⟩ := exists_ratio_max hK hne hfc hgc hg
  set κ := φ (x₀, 0) / φ1 (x₀, 0) with hκ
  have he : φ (x₀, 0) = κ * φ1 (x₀, 0) := by rw [hκ, div_mul_cancel₀ _ (hg x₀ hx₀).ne']
  have hz := hv.comb κ hw
  have hzero : ∀ x ∈ closure Ω, κ * (Real.exp (-lam1 * (x, (0 : ℝ)).2) * φ1 (x, 0)) -
      Real.exp (-lam1 * (x, (0 : ℝ)).2) * φ (x, 0) = 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨x₁, hx₁, hne₁⟩ := hcon
    have h0 : ∀ x ∈ closure Ω, 0 ≤ κ * (Real.exp (-lam1 * (x, (0 : ℝ)).2) * φ1 (x, 0)) -
        Real.exp (-lam1 * (x, (0 : ℝ)).2) * φ (x, 0) := fun x hx => by
      have := hmax x hx
      simp only [mul_zero, Real.exp_zero, one_mul]
      linarith
    have := hpos _ hz h0 ⟨x₁, hx₁, hne₁⟩ x₀ hx₀ T ⟨hT, le_rfl⟩
    simp only at this
    rw [← periodic_closure hT.le hφ.2.1.1 hφ.2.2.2 x₀ hx₀,
      ← periodic_closure hT.le hφ1.2.1.1 hφ1.2.2.2 x₀ hx₀, he] at this
    linarith
  have hall := hz.eqOn H IsEvolSol.zero hzero
  refine ⟨κ, fun X hX => ?_⟩
  have := hall X.1 hX.1 X.2 hX.2
  have hep := Real.exp_pos (-lam1 * X.2)
  have : Real.exp (-lam1 * X.2) * (κ * φ1 X - φ X) = 0 := by
    simp only [Prod.mk.eta] at this; linear_combination this
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h hep.ne'
  · linarith

/-- **Algebraic simplicity.** -/
theorem alg_simple : ¬ ∃ ψ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
    LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 ψ (fun X => lam1 * ψ X + φ1 X) := by
  rintro ⟨ψ, hψ⟩
  have hv := isEvolSol_exp hpt (p0t := p0t) hφ1
  have hW := isEvolSol_gen hpt (p0t := p0t) hφ1 hψ
  have hg : ∀ x ∈ closure Ω, 0 < φ1 (x, 0) := fun x hx => hφ1pos (x, 0) ⟨hx, le_rfl, hT.le⟩
  have hfc : ContinuousOn (fun x => -ψ (x, 0)) (closure Ω) :=
    (hψ.2.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, hT.le⟩).neg
  have hgc : ContinuousOn (fun x => φ1 (x, 0)) (closure Ω) :=
    hφ1.2.1.1.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, hT.le⟩
  obtain ⟨x₀, hx₀, hmax⟩ := exists_ratio_max hK hne hfc hgc hg
  set s := -ψ (x₀, 0) / φ1 (x₀, 0) with hs
  have he : ψ (x₀, 0) + s * φ1 (x₀, 0) = 0 := by
    rw [hs, div_mul_cancel₀ _ (hg x₀ hx₀).ne']; ring
  have hZ := hW.add (hv.smul s)
  have h0 := hZ.nonneg H (fun x hx => by
    have := hmax x hx
    simp only [mul_zero, Real.exp_zero, one_mul, neg_zero, zero_mul, add_zero]
    linarith) x₀ hx₀ T ⟨hT.le, le_rfl⟩
  simp only at h0
  rw [← periodic_closure hT.le hψ.2.1.1 hψ.2.2.2 x₀ hx₀,
    ← periodic_closure hT.le hφ1.2.1.1 hφ1.2.2.2 x₀ hx₀] at h0
  have hep := Real.exp_pos (-lam1 * T)
  have hneg : Real.exp (-lam1 * T) * ψ (x₀, 0) + -T * Real.exp (-lam1 * T) * φ1 (x₀, 0) +
      s * (Real.exp (-lam1 * T) * φ1 (x₀, 0)) =
      -(T * Real.exp (-lam1 * T) * φ1 (x₀, 0)) := by
    linear_combination Real.exp (-lam1 * T) * he
  have : 0 < T * Real.exp (-lam1 * T) * φ1 (x₀, 0) := by
    have := hg x₀ hx₀; positivity
  linarith

include hpos in
/-- **Item 4**: an eigenvalue `μ ∈ ℝ` with a nonnegative nontrivial eigenfunction is `λ₁`. -/
theorem eq_of_nonneg {μ : ℝ} {φ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hφ : LamLou.IsPeriodicParabolicStrongSolution Ω T a b c p p0 φ (fun X => μ * φ X))
    (hnn : ∀ X ∈ closure Ω ×ˢ Icc 0 T, 0 ≤ φ X) (hnt : ∃ X ∈ Ω ×ˢ Ioc 0 T, φ X ≠ 0) :
    μ = lam1 := by
  have hv := isEvolSol_exp hpt (p0t := p0t) hφ1
  have hw := isEvolSol_exp hpt (p0t := p0t) hφ
  have hg : ∀ x ∈ closure Ω, 0 < φ1 (x, 0) := fun x hx => hφ1pos (x, 0) ⟨hx, le_rfl, hT.le⟩
  -- `φ(·, 0) ≢ 0`
  have hne0 : ∃ x ∈ closure Ω, Real.exp (-μ * (x, (0 : ℝ)).2) * φ (x, 0) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨X, hX, hXne⟩ := hnt
    have := hw.eqOn H IsEvolSol.zero hcon X.1 (subset_closure hX.1) X.2
      ⟨hX.2.1.le, hX.2.2⟩
    simp only at this
    rcases mul_eq_zero.1 this with h | h
    · exact (Real.exp_pos _).ne' h
    · exact hXne h
  have hw0 : ∀ x ∈ closure Ω, 0 ≤ Real.exp (-μ * (x, (0 : ℝ)).2) * φ (x, 0) := fun x hx =>
    mul_nonneg (Real.exp_pos _).le (hnn (x, 0) ⟨hx, le_rfl, hT.le⟩)
  -- `φ(·, 0) > 0`
  have hφpos : ∀ x ∈ closure Ω, 0 < φ (x, 0) := fun x hx => by
    have := hpos _ hw hw0 hne0 x hx T ⟨hT, le_rfl⟩
    simp only at this
    rw [← periodic_closure hT.le hφ.2.1.1 hφ.2.2.2 x hx] at this
    exact pos_of_mul_pos_right this (Real.exp_pos _).le
  have hrw : ∀ x ∈ closure Ω, Real.exp (-μ * (x, T).2) * φ (x, T) =
      Real.exp (-μ * T) * (Real.exp (-μ * (x, (0 : ℝ)).2) * φ (x, 0)) := fun x hx => by
    rw [← periodic_closure hT.le hφ.2.1.1 hφ.2.2.2 x hx]; simp
  have hrv : ∀ x ∈ closure Ω, Real.exp (-lam1 * (x, T).2) * φ1 (x, T) =
      Real.exp (-lam1 * T) * (Real.exp (-lam1 * (x, (0 : ℝ)).2) * φ1 (x, 0)) := fun x hx => by
    rw [← periodic_closure hT.le hφ1.2.1.1 hφ1.2.2.2 x hx]; simp
  have h1 := rate_le H hT hK hw hv hrw hrv (fun x hx => by simpa using hg x hx)
    (by obtain ⟨x, hx, -⟩ := hne0; exact ⟨x, hx, by simpa using hφpos x hx⟩)
  obtain ⟨x₂, hx₂⟩ := hne
  have h2 := rate_le H hT hK hv hw hrv hrw (fun x hx => by simpa using hφpos x hx)
    ⟨x₂, hx₂, by simpa using hg x₂ hx₂⟩
  have h3 := Real.exp_injective (le_antisymm h1 h2)
  exact mul_right_cancel₀ hT.ne' (by linarith : μ * T = lam1 * T)

end Items

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
