/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Eigenvalue
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Equality

/-!
# Necessity of `μ_1 < 0` for a positive logistic equilibrium (Lam–Lou, Proposition 5.2.1)

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 101,
Proposition 5.2.1: "Model (5.11) has a nonnegative, nontrivial equilibrium `θ` if and only if
`μ_1 < 0`." This file proves the "only if" part, for a general operator
`L = -aⁱʲDᵢⱼ - bⁱDᵢ - m` with oblique boundary operator `B = pⁱDᵢ + p₀` (Remark 5.2.3: "The
dichotomy of Theorem 5.2.2 holds for general elliptic operators `𝓛` and general oblique boundary
conditions `𝓑`") and a heterogeneous crowding coefficient `g > 0` (the book has `g ≡ 1`).

An equilibrium `θ` of `θ_t = -Lθ - gθ²` is encoded as a classical solution of the linear problem
`-aⁱʲDᵢⱼθ - bⁱDᵢθ - (m - gθ)θ = 0`, `Bθ = 0` (`IsObliqueClassicalSolution` with zeroth-order
coefficient `m - gθ` and eigenvalue `0`).

The book's proof multiplies by `φ_1` and integrates by parts. Here: `θ > 0` on `Ω̄` by the strong
maximum principle (`Comparison.pos_of_classical`), so `gθ ≥ ε > 0` on the compact set `Ω̄`, and
`Lθ = -gθ² ≤ -εθ`; `θ` is a nonnegative nontrivial subsolution for `μ̄ = -ε`, so `μ_1 ≤ -ε`
(the comparison behind Lemma 1.3.13, `Comparison.le_of_isSubDatumAt`).

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch05.isSubDatumAt_of_classical_of_le`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.principalEigenvalue_neg_of_equilibrium`
* `ReactionDiffusionLib.LamLou.Internal.Ch05.not_exists_equilibrium_of_principalEigenvalue_nonneg`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Proposition 5.2.1 and Remark 5.2.3, pp. 101–102; Lemma 1.3.13, p. 20.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch05

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open ReactionDiffusionLib.LamLou.Internal.Comparison
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- Changing the zeroth-order coefficient of `nonDivergenceOp`. -/
theorem nonDivergenceOp_change_c (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c c' u : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c u x = nonDivergenceOp a b c' u x + (c x - c' x) * u x := by
  simp only [nonDivergenceOp_def]
  ring

/-- **Classical solutions for a smaller zeroth-order coefficient are subsolutions.** If `w` is a
classical solution of `L' w = μ w`, `B w = 0`, where `L'` has zeroth-order coefficient `c'`, and
`(μ + c' - c) w ≤ μ' w` in `Ω`, then `w` has local subsolution data for `L w ≤ μ' w`, `B w ≤ 0`
(`L` with zeroth-order coefficient `c`). -/
theorem isSubDatumAt_of_classical_of_le {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c c' p0 : EuclideanSpace ℝ (Fin n) → ℝ} {μ μ' : ℝ} {w : EuclideanSpace ℝ (Fin n) → ℝ}
    (hw : IsObliqueClassicalSolution Ω a b c' p p0 μ w)
    (hle : ∀ x ∈ Ω, (μ + c' x - c x) * w x ≤ μ' * w x) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsSubDatumAt Ω a b c p p0 μ' w x₀ := by
  have hsub := (isDatumAt_of_classical hΩo hw x₀).2
  obtain ⟨hC2, hwc, Dw, hDwc, hDweq, hL, hB⟩ := hw
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  refine ⟨fun hx₀Ω η hη => ?_, hsub.2⟩
  obtain ⟨r, hr, hrΩ, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hΩo hx₀Ω hC2
  have hcont : ContinuousAt w x₀ := hwc.continuousAt (closure_mem_nhds hΩo hx₀Ω)
  obtain ⟨r2, hr2, hr2'⟩ := Metric.continuousAt_iff.1 hcont (η / (|μ'| + 1)) (by positivity)
  have hρr : ball x₀ (min r r2) ⊆ ball x₀ r := ball_subset_ball (min_le_left _ _)
  refine ⟨min r r2, lt_min hr hr2, hρr.trans hrΩ, θ', classD θ', classD2 θ',
    hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hθ'2, hθ'2.continuous.continuousOn,
    fun x hx => (heq x (hρr hx)).eq_of_nhds.le, (heq x₀ (mem_ball_self hr)).eq_of_nhds,
    ae_restrict_of_forall_mem measurableSet_ball fun x hx => ?_⟩
  have hxr : x ∈ ball x₀ r := hρr hx
  rw [strongOp_classD, nonDivergenceOp_congr a b c (heq x hxr),
    nonDivergenceOp_change_c a b c c' w x, (heq x₀ (mem_ball_self hr)).eq_of_nhds]
  have h1 : -nonDivergenceOp a b c' w x = μ * w x := hL x (hrΩ hxr)
  have h2 := hle x (hrΩ hxr)
  have h3 := hr2' (lt_of_lt_of_le hx (min_le_right _ _))
  rw [Real.dist_eq] at h3
  have h4 : μ' * (w x - w x₀) < η := by
    calc μ' * (w x - w x₀) ≤ |μ'| * |w x - w x₀| := by
          rw [← abs_mul]
          exact le_abs_self _
      _ ≤ |μ'| * (η / (|μ'| + 1)) := mul_le_mul_of_nonneg_left h3.le (abs_nonneg _)
      _ < η := by
          rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
          nlinarith [abs_nonneg μ']
  nlinarith

/-- The standing setting is unchanged when the zeroth-order coefficient is replaced by another
function continuous on `Ω̄`. -/
theorem isObliqueEllipticSetting_change_c {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c c' p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hc' : ContinuousOn c' (closure Ω)) : IsObliqueEllipticSetting Ω a b c' p p0 := by
  obtain ⟨hΩ, ha, hb, -, hell, hp, hp0⟩ := hset
  exact ⟨hΩ, ha, hb, hc', hell, hp, hp0⟩

/-- **Lam–Lou, Proposition 5.2.1, "only if"** (general `L`, `B` as in Remark 5.2.3,
heterogeneous `g > 0`). Let `μ_1` be the principal eigenvalue of `L φ = μ φ`, `B φ = 0`, with
`L = -aⁱʲDᵢⱼ - bⁱDᵢ - m`. If `θ ≥ 0`, `θ ≢ 0`, is a classical solution of
`-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`, `Bθ = 0` on `∂Ω`, where `g` is continuous and positive on
`Ω̄`, then `μ_1 < 0`. -/
theorem principalEigenvalue_neg_of_equilibrium {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p p0 μ1)
    {g θ : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x)
    (hθ : IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ x) p p0 0 θ)
    (hθ_nonneg : ∀ x ∈ closure Ω, 0 ≤ θ x) (hθ_ne : ∃ x ∈ closure Ω, θ x ≠ 0) :
    μ1 < 0 := by
  have hΩb := (isSmoothConnectedDomain_iff.mp hset.1).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  have hθc : ContinuousOn θ (closure Ω) := hθ.2.1
  have hset' : IsObliqueEllipticSetting Ω a b (fun x => m x - g x * θ x) p p0 :=
    isObliqueEllipticSetting_change_c hset (hset.2.2.2.1.sub (hg.mul hθc))
  have hpos := pos_of_classical hset' hθ hθ_nonneg hθ_ne
  obtain ⟨x₁, hx₁, -⟩ := hθ_ne
  obtain ⟨xm, hxm, hmin⟩ := hcpt.exists_isMinOn ⟨x₁, hx₁⟩ (hg.mul hθc)
  set ε := g xm * θ xm with hε
  have hεpos : 0 < ε := mul_pos (hg_pos xm hxm) (hpos xm hxm)
  have hεle : ∀ x ∈ closure Ω, ε ≤ g x * θ x := fun x hx => hmin hx
  obtain ⟨lam, K, hlam, hell, hK⟩ := setting_data hset
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have h := le_of_isSubDatumAt hset.1 hlam hell hK hset.2.2.2.2.2.1 hset.2.2.2.2.2.2 hφ hφpos
    hθc hθ_nonneg ⟨x₁, hx₁, (hpos x₁ hx₁).ne'⟩ fun x₀ _ =>
      isSubDatumAt_of_classical_of_le (μ' := -ε) hΩo hθ (fun x hx => by
        have h1 := hεle x (subset_closure hx)
        have h2 := (hpos x (subset_closure hx)).le
        nlinarith) x₀
  linarith

/-- **Lam–Lou, Proposition 5.2.1, "only if", contrapositive**: if `μ_1 ≥ 0`, there is no
nonnegative nontrivial classical solution of `-aⁱʲDᵢⱼθ - bⁱDᵢθ = θ(m - gθ)` in `Ω`, `Bθ = 0` on
`∂Ω` (`g` continuous and positive on `Ω̄`). -/
theorem not_exists_equilibrium_of_principalEigenvalue_nonneg
    {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {m p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b m p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b m p p0 μ1) (hμ1_nonneg : 0 ≤ μ1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : ContinuousOn g (closure Ω))
    (hg_pos : ∀ x ∈ closure Ω, 0 < g x) :
    ¬ ∃ θ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueClassicalSolution Ω a b (fun x => m x - g x * θ x) p p0 0 θ ∧
        (∀ x ∈ closure Ω, 0 ≤ θ x) ∧ ∃ x ∈ closure Ω, θ x ≠ 0 := by
  rintro ⟨θ, hθ, hθ_nonneg, hθ_ne⟩
  exact (principalEigenvalue_neg_of_equilibrium hset hμ1 hg hg_pos hθ hθ_nonneg hθ_ne).not_ge
    hμ1_nonneg

end ReactionDiffusionLib.LamLou.Internal.Ch05

end
