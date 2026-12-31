/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Comparison.Positivity
public import ReactionDiffusionLib.LamLou.Internal.Comparison.Data
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Dichotomy
import ReactionDiffusionLib.LamLou.Internal.GenMaxPrinciple.Lemma139
import ReactionDiffusionLib.LamLou.Internal.StrongMax.Lemma135Main
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.Cor924Setup

/-!
# The equality cases of Lam–Lou, Lemmas 1.3.12 and 1.3.13, given interior regularity

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, p. 19:
the book assumes in addition, for simplicity, that `a^{ij}, b^i, c ∈ C^α(Ω̄)` and
`p^i ∈ C^{1+α}(Ω̄)`, so that Schauder theory gives `φ ∈ C^{2+α}(Ω̄)` for the principal
eigenfunction. The proofs
of the equality cases (p. 20) show `w ∈ span{φ}` by Corollary 1.3.10, which needs `φ` to be a
solution in the generalized sense.

This file proves the equality cases under the hypothesis that the strong eigenfunctions for
`μ_1` are of class `C²` in `Ω` (`hreg`; this is the interior Schauder regularity of strong
solutions with Hölder coefficients, Gilbarg–Trudinger, Theorem 9.19, proved in
`Internal.InteriorRegularity.contDiffOn_of_isObliqueStrongSolution`). With `φ ∈ C²(Ω)`:
* `φ` satisfies `L φ = μ_1 φ` at every point of `Ω` (`neg_nonDivergenceOp_eq_of_strong`);
* `v = φ - k w` (resp. `w - k φ`) is a generalized subsolution of `(L - μ_1) v ≤ 0` that is `≤ 0`
  and vanishes somewhere on `Ω̄`; the strong maximum principle and Hopf's lemma for generalized
  subsolutions, with the oblique boundary inequality, give `v ≡ 0` (`eq_zero_of_touch`);
* hence `w` is a multiple of `φ` and a classical solution.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Comparison.classical_of_eq_super`
* `ReactionDiffusionLib.LamLou.Internal.Comparison.classical_of_eq_sub`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Comparison

open MeasureTheory Metric Set Filter Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped ENNReal RealInnerProductSpace ContDiff NNReal

variable {n : ℕ}

/-- `L` is linear on `C²(ℝⁿ)`. -/
theorem nonDivergenceOp_lin (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c : EuclideanSpace ℝ (Fin n) → ℝ) {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) (s t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b c (fun y => s * f y + t * g y) x =
      s * nonDivergenceOp a b c f x + t * nonDivergenceOp a b c g x := by
  have hfd := hf.differentiable (by norm_num)
  have hgd := hg.differentiable (by norm_num)
  have hf1 : Differentiable ℝ (fderiv ℝ f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hg1 : Differentiable ℝ (fderiv ℝ g) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h1 : fderiv ℝ (fun y => s * f y + t * g y) =
      fun y => s • fderiv ℝ f y + t • fderiv ℝ g y := by
    funext y
    rw [fderiv_fun_add ((hfd y).const_mul s) ((hgd y).const_mul t), fderiv_const_mul (hfd y),
      fderiv_const_mul (hgd y)]
  have h2 : ∀ y, fderiv ℝ (fun y => s • fderiv ℝ f y + t • fderiv ℝ g y) y =
      s • fderiv ℝ (fderiv ℝ f) y + t • fderiv ℝ (fderiv ℝ g) y := fun y => by
    rw [fderiv_fun_add (f := fun y => s • fderiv ℝ f y) (g := fun y => t • fderiv ℝ g y)
        ((hf1 y).const_smul s) ((hg1 y).const_smul t),
      fderiv_fun_const_smul (hf1 y), fderiv_fun_const_smul (hg1 y)]
  have hD : classD (fun y => s * f y + t * g y) =
      fun i y => s * classD f i y + t * classD g i y := by
    funext i y
    simp only [classD, h1, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  have hD2 : classD2 (fun y => s * f y + t * g y) =
      fun i j y => s * classD2 f i j y + t * classD2 g i j y := by
    funext i j y
    simp only [classD2, h1, h2, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  rw [← strongOp_classD, hD, hD2, strongOp_lin, strongOp_classD, strongOp_classD]

/-- **A `C²` strong solution solves pointwise.** If `φ ∈ W^{2,n+2}(Ω)` is continuous and of class
`C²` in `Ω`, `-Lφ = f` a.e. in `Ω` with `f` continuous, and the coefficients are continuous on
`Ω̄`, then `-L φ = f` at every point of `Ω` (with classical derivatives). -/
theorem neg_nonDivergenceOp_eq_of_strong {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩo : IsOpen Ω)
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : EuclideanSpace ℝ (Fin n) → ℝ} (ha : ContinuousOn a (closure Ω))
    (hb : ContinuousOn b (closure Ω)) (hc : ContinuousOn c (closure Ω))
    {φ f : EuclideanSpace ℝ (Fin n) → ℝ} {Dφ : Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    {D2φ : Fin n → Fin n → EuclideanSpace ℝ (Fin n) → ℝ}
    (hW : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) φ Dφ D2φ) (hf : ContinuousOn f Ω)
    (hL : ∀ᵐ x ∂(volume.restrict Ω), -strongOp a b c φ Dφ D2φ x = f x)
    (hφ2 : ContDiffOn ℝ 2 φ Ω) : ∀ x ∈ Ω, -nonDivergenceOp a b c φ x = f x := by
  intro x hx
  have hq1 : (1 : ℝ≥0∞) ≤ ((n + 2 : ℕ) : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n + 2)
  obtain ⟨r, hr, hrΩ, φ', hφ'2, heq⟩ := exists_contDiff_eventuallyEq hΩo hx hφ2
  have hW1 := ReactionDiffusionLib.GilbargTrudinger.Internal.GT98.HasW2pWeakDerivs.mono' hW hrΩ
  have hW2 : HasW2pWeakDerivs (ball x r) ((n + 2 : ℕ) : ℝ≥0∞) φ' (classD φ') (classD2 φ') :=
    hasW2pWeakDerivs_of_contDiff isBounded_ball hq1 hφ'2
  have hae : φ =ᵐ[volume.restrict (ball x r)] φ' :=
    ae_restrict_of_forall_mem measurableSet_ball fun y hy => (heq y hy).eq_of_nhds.symm
  have hg : ∀ᵐ y ∂(volume.restrict (ball x r)), ∀ i, Dφ i y = classD φ' i y :=
    ae_all_iff.2 fun i => PrincipalEigen.HasW2pWeakDerivs.ae_eq_grad isOpen_ball hW1 hW2 hae i
  have hh : ∀ᵐ y ∂(volume.restrict (ball x r)), ∀ i j, D2φ i j y = classD2 φ' i j y :=
    ae_all_iff.2 fun i => ae_all_iff.2 fun j =>
      PrincipalEigen.HasW2pWeakDerivs.ae_eq_hess isOpen_ball hW1 hW2 hae i j
  have hae2 : (fun y => -nonDivergenceOp a b c φ' y) =ᵐ[volume.restrict (ball x r)] f := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hrΩ hL, hg, hh,
      ae_restrict_mem measurableSet_ball] with y h1 h2 h3 hy
    rw [← strongOp_classD, ← h1]
    simp only [strongOp, h2, h3, (heq y hy).eq_of_nhds]
  have hcont : ContinuousOn (fun y => -nonDivergenceOp a b c φ' y) (ball x r) :=
    ((continuousOn_nonDivergenceOp ha hb hc hφ'2).mono (hrΩ.trans subset_closure)).neg
  have h := Measure.eqOn_open_of_ae_eq hae2 isOpen_ball hcont (hf.mono hrΩ) (mem_ball_self hr)
  simp only at h
  rwa [nonDivergenceOp_congr a b c (heq x (mem_ball_self hr))] at h

/-- **Strong maximum principle and Hopf's lemma, combined.** In the standing setting, let `v ≤ 0`
be continuous on `Ω̄`, touched from below by `C²` subsolutions of `L' = -aⁱʲDᵢⱼ - bⁱDᵢ - c'` at
every point of `Ω` (`|c'| ≤ γ` in `Ω`), and `v(x₀) = 0` for some `x₀ ∈ Ω̄`; if `x₀ ∈ ∂Ω`, let
some `C¹` function `g ≤ v` near `x₀` with `g(x₀) = 0` have `pⁱDᵢg(x₀) ≤ 0`. Then `v ≡ 0` on
`Ω̄`. -/
theorem eq_zero_of_touch {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 c' : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {γ : ℝ} (hc' : ∀ x ∈ Ω, |c' x| ≤ γ) {v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hvc : ContinuousOn v (closure Ω)) (hvle : ∀ x ∈ closure Ω, v x ≤ 0)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ closure Ω) (hv0 : v x₀ = 0)
    (htouch : ∀ x ∈ Ω, IsSubTouchedAt a b c' v x)
    (hbd : x₀ ∈ frontier Ω → ∃ r > 0, ∃ (g : EuclideanSpace ℝ (Fin n) → ℝ)
      (Dg : Fin n → EuclideanSpace ℝ (Fin n) → ℝ),
      ContinuousOn g (closure Ω ∩ ball x₀ r) ∧
      (∀ i, ContinuousOn (Dg i) (closure Ω ∩ ball x₀ r)) ∧
      (∀ x ∈ Ω ∩ ball x₀ r,
        HasFDerivAt g (∑ i, Dg i x • EuclideanSpace.proj (𝕜 := ℝ) i) x) ∧
      (∀ x ∈ closure Ω ∩ ball x₀ r, g x ≤ v x) ∧ g x₀ = 0 ∧
      ∑ i, p x₀ i * Dg i x₀ ≤ 0) :
    ∀ x ∈ closure Ω, v x = 0 := by
  obtain ⟨hΩ, ha, hb, hc, ⟨lam, hlam, hell⟩, hp, -⟩ := hset
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hΩc := (isSmoothConnectedDomain_iff.mp hΩ).2
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  have hqf : ∀ x ∈ Ω, ∀ ξ : EuclideanSpace ℝ (Fin n),
      lam * ‖ξ‖ ^ 2 ≤ (a x).toQuadraticForm' ξ := fun x hx ξ => by
    rw [toQuadraticForm'_eq_sum']
    exact hell x hx ξ
  have htr : ∀ x ∈ Ω, (a x).trace ≤ n * K := fun x hx =>
    trace_le_of_abs_le (hK x (subset_closure hx)).1
  have hbK : ∀ x ∈ Ω, ‖b x‖ ≤ K := fun x hx => (hK x (subset_closure hx)).2.1
  by_cases hin : ∃ x₁ ∈ Ω, v x₁ = 0
  · obtain ⟨x₁, hx₁, h0⟩ := hin
    have hz := eqOn_zero_of_isSubTouchedAt hΩo hΩc.isPreconnected hlam hqf htr hbK hc'
      (hvc.mono subset_closure) (fun x hx => hvle x (subset_closure hx)) htouch hx₁ h0
    exact eq_zero_on_closure hvc hz
  push Not at hin
  have hneg : ∀ x ∈ Ω, v x < 0 := fun x hx => lt_of_le_of_ne (hvle x (subset_closure hx)) (hin x hx)
  have hx₀Ω : x₀ ∉ Ω := fun h => hin x₀ h hv0
  have hfr : x₀ ∈ frontier Ω := ⟨hx₀, by rwa [hΩo.interior_eq]⟩
  obtain ⟨r, hr, g, Dg, hgc, hDgc, hfd, hgv, hg0, hB⟩ := hbd hfr
  have key := sum_mul_pos_of_isSubTouchedAt hΩb hlam hqf htr hbK hc' hvc hvle hneg htouch hfr
    hv0 hr hgc hDgc hfd hgv hg0 (hp x₀ hfr)
  linarith

/-- `L` with zeroth-order coefficient `c + μ`. -/
theorem nonDivergenceOp_add_const (a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (c g : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    nonDivergenceOp a b (fun x => c x + μ) g x = nonDivergenceOp a b c g x + μ * g x := by
  simp only [nonDivergenceOp_def]
  ring

/-- **A multiple of a `C²` strong eigenfunction is a classical eigenfunction.** -/
theorem classical_of_eq_mul {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hφ : IsObliqueStrongSolution Ω a b c p p0 φ (fun x => μ1 * φ x)) (hφ2 : ContDiffOn ℝ 2 φ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure Ω)) {s : ℝ}
    (hws : ∀ x ∈ closure Ω, w x = s * φ x) :
    IsObliqueClassicalSolution Ω a b c p p0 μ1 w := by
  obtain ⟨hΩ, ha, hb, hc, -, -, -⟩ := hset
  have hΩo := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  obtain ⟨hφc, Dφ, D2φ, hφW, hDφc, hφL, hφB⟩ := hφ
  have hφWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) φ Dφ D2φ :=
    hφW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  have hφeq := neg_nonDivergenceOp_eq_of_strong hΩo ha hb hc hφWq
    ((continuousOn_const.mul hφc).mono subset_closure) hφL hφ2
  have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hφWq (hφc.mono subset_closure)
    fun i => (hDφc i).mono subset_closure
  have hev : ∀ x ∈ Ω, w =ᶠ[𝓝 x] fun y => s * φ y := fun x hx =>
    Filter.eventually_of_mem (hΩo.mem_nhds hx) fun y hy => hws y (subset_closure hy)
  refine ⟨(contDiffOn_const.mul hφ2).congr fun x hx => hws x (subset_closure hx), hw_cont,
    fun x => s • ∑ i, Dφ i x • EuclideanSpace.proj (𝕜 := ℝ) i,
    (continuousOn_finsetSum _ fun i _ => (hDφc i).smul continuousOn_const).const_smul s,
    fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rw [(hev x hx).fderiv_eq, fderiv_const_mul (hφfd x hx).differentiableAt, (hφfd x hx).fderiv]
  · obtain ⟨r, hr, hrΩ, φ', hφ'2, heq⟩ := exists_contDiff_eventuallyEq hΩo hx hφ2
    have hev' : w =ᶠ[𝓝 x] fun y => s * φ' y + 0 * φ' y := by
      filter_upwards [hev x hx, heq x (mem_ball_self hr)] with y h1 h2
      rw [h1, h2]
      ring
    rw [nonDivergenceOp_congr a b c hev', nonDivergenceOp_lin a b c hφ'2 hφ'2,
      nonDivergenceOp_congr a b c (heq x (mem_ball_self hr)), hws x (subset_closure hx)]
    have h1 : -nonDivergenceOp a b c φ x = μ1 * φ x := hφeq x hx
    linear_combination s * h1
  · simp only [_root_.smul_apply, sum_smul_proj_apply, smul_eq_mul]
    rw [hws x (frontier_subset_closure hx)]
    have := hφB x hx
    linear_combination s * this

/-- **Lam–Lou, Lemma 1.3.12, equality case** (given interior regularity of the strong
eigenfunctions): a positive generalized supersolution of `L w ≥ μ_1 w`, `B w ≥ 0` is a
classical solution of `L w = μ_1 w`, `B w = 0`. -/
theorem classical_of_eq_super {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    (hreg : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 ψ (fun x => μ1 * ψ x) → ContDiffOn ℝ 2 ψ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_pos : ∀ x ∈ closure Ω, 0 < w x) (hw : IsObliqueGenSupersolution Ω Ω a b c p p0 μ1 w) :
    IsObliqueClassicalSolution Ω a b c p p0 μ1 w := by
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have hφ2 := hreg φ hφ
  have hset' := hset
  obtain ⟨hΩ, ha, hb, hc, -, -, -⟩ := hset'
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₁, hx₁⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  have hφ' := hφ
  obtain ⟨hφc, Dφ, D2φ, hφW, hDφc, hφL, hφB⟩ := hφ'
  have hφWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) φ Dφ D2φ :=
    hφW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  have hφeq := neg_nonDivergenceOp_eq_of_strong hΩo ha hb hc hφWq
    ((continuousOn_const.mul hφc).mono subset_closure) hφL hφ2
  have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hφWq (hφc.mono subset_closure)
    fun i => (hDφc i).mono subset_closure
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn ⟨x₁, subset_closure hx₁⟩
    (hφc.div hw_cont fun x hx => (hw_pos x hx).ne')
  set k := φ x₀ / w x₀ with hkdef
  have hk : 0 < k := div_pos (hφpos x₀ hx₀) (hw_pos x₀ hx₀)
  have hle : ∀ x ∈ closure Ω, φ x ≤ k * w x := fun x hx => by
    have := hmax hx
    simp only [mem_ofPred_eq, Pi.div_apply] at this
    rwa [div_le_iff₀ (hw_pos x hx)] at this
  have hx₀eq : φ x₀ = k * w x₀ := (div_mul_cancel₀ _ (hw_pos x₀ hx₀).ne').symm
  have hzero : ∀ x ∈ closure Ω, φ x - k * w x = 0 := by
    refine eq_zero_of_touch (c' := fun x => c x + μ1) (γ := K + |μ1|) hset
      (fun x hx => (abs_add_le _ _).trans (by linarith [(hK x (subset_closure hx)).2.2]))
      (hφc.sub (continuousOn_const.mul hw_cont)) (fun x hx => by linarith [hle x hx]) hx₀
      (by rw [hx₀eq]; ring) (fun x hx => ?_) (fun hfr => ?_)
    · obtain ⟨V, hV, hxV, θ, hθ2, hwθ, hθ0, hL, -⟩ := hw x (Or.inl hx)
      obtain ⟨r1, hr1, -, φ', hφ'2, heqφ⟩ := exists_contDiff_eventuallyEq hΩo hx hφ2
      obtain ⟨r2, hr2, -, θ', hθ'2, heqθ⟩ := exists_contDiff_eventuallyEq hV hxV hθ2
      have e1 := (heqφ x (mem_ball_self hr1)).eq_of_nhds
      have e2 := (heqθ x (mem_ball_self hr2)).eq_of_nhds
      refine ⟨fun y => 1 * φ' y + (-k) * θ' y,
        (contDiffAt_const.mul hφ'2.contDiffAt).add (contDiffAt_const.mul hθ'2.contDiffAt),
        ?_, ?_, ?_⟩
      · filter_upwards [heqφ x (mem_ball_self hr1), heqθ x (mem_ball_self hr2),
          hΩo.mem_nhds hx, hV.mem_nhds hxV] with y h1 h2 h3 h4
        rw [h1, h2]
        have := mul_le_mul_of_nonneg_left (hwθ y ⟨h4, subset_closure h3⟩) hk.le
        linarith
      · simp only
        rw [e1, e2, hθ0]
        ring
      · rw [nonDivergenceOp_add_const, nonDivergenceOp_lin a b c hφ'2 hθ'2,
          nonDivergenceOp_congr a b c (heqφ x (mem_ball_self hr1)),
          nonDivergenceOp_congr a b c (heqθ x (mem_ball_self hr2)), e1, e2]
        have h1 : -nonDivergenceOp a b c φ x = μ1 * φ x := hφeq x hx
        have h2 := mul_le_mul_of_nonneg_left (hL hx) hk.le
        nlinarith
    · obtain ⟨V, hV, hxV, θ, hθ2, hwθ, hθ0, -, hB⟩ := hw x₀ (Or.inr ⟨hfr, hfr⟩)
      obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hxV hθ2
      have e2 := (heq x₀ (mem_ball_self hr)).eq_of_nhds
      refine ⟨r, hr, fun y => 1 * φ y + (-k) * θ' y,
        fun i y => 1 * Dφ i y + (-k) * classD θ' i y,
        (continuousOn_const.mul (hφc.mono inter_subset_left)).add
          (continuousOn_const.mul hθ'2.continuous.continuousOn),
        fun i => (continuousOn_const.mul ((hDφc i).mono inter_subset_left)).add
          (continuousOn_const.mul (continuous_classD hθ'2 i).continuousOn),
        fun y hy => hasFDerivAt_lin (hφfd y hy.1) (hasFDerivAt_classD hθ'2 y) 1 (-k),
        fun y hy => ?_, ?_, ?_⟩
      · simp only
        rw [(heq y hy.2).eq_of_nhds]
        have := mul_le_mul_of_nonneg_left (hwθ y ⟨hrV hy.2, hy.1⟩) hk.le
        linarith
      · simp only
        rw [e2, hθ0, hx₀eq]
        ring
      · rw [sum_mul_lin]
        simp only [classD]
        rw [sum_mul_apply_single, (heq x₀ (mem_ball_self hr)).fderiv_eq]
        have h1 := hφB x₀ hfr
        have h2 := mul_le_mul_of_nonneg_left (hB ⟨hfr, hfr⟩) hk.le
        have e : p0 x₀ * φ x₀ = p0 x₀ * (k * θ x₀) := by rw [hθ0, hx₀eq]
        nlinarith
  exact classical_of_eq_mul hset hφ hφ2 hw_cont (s := k⁻¹) fun x hx => by
    have := hzero x hx
    field_simp
    linarith

/-- **Lam–Lou, Lemma 1.3.13, equality case** (given interior regularity of the strong
eigenfunctions): a nonnegative nontrivial generalized subsolution of `L w ≤ μ_1 w`, `B w ≤ 0` is
a classical solution of `L w = μ_1 w`, `B w = 0`. -/
theorem classical_of_eq_sub {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {a : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {b p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c p0 : EuclideanSpace ℝ (Fin n) → ℝ} (hset : IsObliqueEllipticSetting Ω a b c p p0)
    {μ1 : ℝ} (hμ1 : IsObliquePrincipalEigenvalue Ω a b c p p0 μ1)
    (hreg : ∀ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      IsObliqueStrongSolution Ω a b c p p0 ψ (fun x => μ1 * ψ x) → ContDiffOn ℝ 2 ψ Ω)
    {w : EuclideanSpace ℝ (Fin n) → ℝ} (hw_cont : ContinuousOn w (closure Ω))
    (hw_nonneg : ∀ x ∈ closure Ω, 0 ≤ w x) (hw_ne : ∃ x ∈ closure Ω, w x ≠ 0)
    (hw : IsObliqueGenSubsolution Ω Ω a b c p p0 μ1 w) :
    IsObliqueClassicalSolution Ω a b c p p0 μ1 w := by
  obtain ⟨φ, hφ, hφpos, -⟩ := hμ1
  have hφ2 := hreg φ hφ
  have hset' := hset
  obtain ⟨hΩ, ha, hb, hc, -, -, -⟩ := hset'
  have hΩb := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo := hΩb.isOpen
  have hcpt := hΩb.isBounded.isCompact_closure
  obtain ⟨x₂, hx₂, hwx₂⟩ := hw_ne
  have hwx₂pos : 0 < w x₂ := lt_of_le_of_ne (hw_nonneg x₂ hx₂) (Ne.symm hwx₂)
  obtain ⟨K, hK⟩ := exists_coeff_bound hΩb.isBounded ha hb hc
  have hφ' := hφ
  obtain ⟨hφc, Dφ, D2φ, hφW, hDφc, hφL, hφB⟩ := hφ'
  have hφWq : HasW2pWeakDerivs Ω ((n + 2 : ℕ) : ℝ≥0∞) φ Dφ D2φ :=
    hφW _ (by exact_mod_cast (by omega : 1 < n + 2)) (ENNReal.natCast_lt_top _)
  have hφeq := neg_nonDivergenceOp_eq_of_strong hΩo ha hb hc hφWq
    ((continuousOn_const.mul hφc).mono subset_closure) hφL hφ2
  have hφfd := Internal.hasFDerivAt_of_hasW2pWeakDerivs hΩo hφWq (hφc.mono subset_closure)
    fun i => (hDφc i).mono subset_closure
  obtain ⟨x₀, hx₀, hmax⟩ := hcpt.exists_isMaxOn ⟨x₂, hx₂⟩
    (hw_cont.div hφc fun x hx => (hφpos x hx).ne')
  set k := w x₀ / φ x₀ with hkdef
  have hle : ∀ x ∈ closure Ω, w x ≤ k * φ x := fun x hx => by
    have := hmax hx
    simp only [mem_ofPred_eq, Pi.div_apply] at this
    rwa [div_le_iff₀ (hφpos x hx)] at this
  have hk : 0 < k := by
    have h1 := hle x₂ hx₂
    have h2 := hφpos x₂ hx₂
    by_contra hk
    push Not at hk
    nlinarith
  have hx₀eq : w x₀ = k * φ x₀ := (div_mul_cancel₀ _ (hφpos x₀ hx₀).ne').symm
  have hzero : ∀ x ∈ closure Ω, w x - k * φ x = 0 := by
    refine eq_zero_of_touch (c' := fun x => c x + μ1) (γ := K + |μ1|) hset
      (fun x hx => (abs_add_le _ _).trans (by linarith [(hK x (subset_closure hx)).2.2]))
      (hw_cont.sub (continuousOn_const.mul hφc)) (fun x hx => by linarith [hle x hx]) hx₀
      (by rw [hx₀eq]; ring) (fun x hx => ?_) (fun hfr => ?_)
    · obtain ⟨V, hV, hxV, θ, hθ2, hθw, hθ0, hL, -⟩ := hw x (Or.inl hx)
      obtain ⟨r1, hr1, -, φ', hφ'2, heqφ⟩ := exists_contDiff_eventuallyEq hΩo hx hφ2
      obtain ⟨r2, hr2, -, θ', hθ'2, heqθ⟩ := exists_contDiff_eventuallyEq hV hxV hθ2
      have e1 := (heqφ x (mem_ball_self hr1)).eq_of_nhds
      have e2 := (heqθ x (mem_ball_self hr2)).eq_of_nhds
      refine ⟨fun y => 1 * θ' y + (-k) * φ' y,
        (contDiffAt_const.mul hθ'2.contDiffAt).add (contDiffAt_const.mul hφ'2.contDiffAt),
        ?_, ?_, ?_⟩
      · filter_upwards [heqφ x (mem_ball_self hr1), heqθ x (mem_ball_self hr2),
          hΩo.mem_nhds hx, hV.mem_nhds hxV] with y h1 h2 h3 h4
        rw [h1, h2]
        have := hθw y ⟨h4, subset_closure h3⟩
        linarith
      · simp only
        rw [e1, e2, hθ0]
        ring
      · rw [nonDivergenceOp_add_const, nonDivergenceOp_lin a b c hθ'2 hφ'2,
          nonDivergenceOp_congr a b c (heqφ x (mem_ball_self hr1)),
          nonDivergenceOp_congr a b c (heqθ x (mem_ball_self hr2)), e1, e2]
        have h1 : -nonDivergenceOp a b c φ x = μ1 * φ x := hφeq x hx
        have h2 := hL hx
        nlinarith
    · obtain ⟨V, hV, hxV, θ, hθ2, hθw, hθ0, -, hB⟩ := hw x₀ (Or.inr ⟨hfr, hfr⟩)
      obtain ⟨r, hr, hrV, θ', hθ'2, heq⟩ := exists_contDiff_eventuallyEq hV hxV hθ2
      have e2 := (heq x₀ (mem_ball_self hr)).eq_of_nhds
      refine ⟨r, hr, fun y => 1 * θ' y + (-k) * φ y,
        fun i y => 1 * classD θ' i y + (-k) * Dφ i y,
        (continuousOn_const.mul hθ'2.continuous.continuousOn).add
          (continuousOn_const.mul (hφc.mono inter_subset_left)),
        fun i => (continuousOn_const.mul (continuous_classD hθ'2 i).continuousOn).add
          (continuousOn_const.mul ((hDφc i).mono inter_subset_left)),
        fun y hy => hasFDerivAt_lin (hasFDerivAt_classD hθ'2 y) (hφfd y hy.1) 1 (-k),
        fun y hy => ?_, ?_, ?_⟩
      · simp only
        rw [(heq y hy.2).eq_of_nhds]
        have := hθw y ⟨hrV hy.2, hy.1⟩
        linarith
      · simp only
        rw [e2, hθ0, hx₀eq]
        ring
      · rw [sum_mul_lin]
        simp only [classD]
        rw [sum_mul_apply_single, (heq x₀ (mem_ball_self hr)).fderiv_eq]
        have h1 := hφB x₀ hfr
        have hB' := hB ⟨hfr, hfr⟩
        have h1' := congrArg (fun t => k * t) h1
        simp only [mul_zero] at h1'
        have e : p0 x₀ * θ x₀ = p0 x₀ * (k * φ x₀) := by rw [hθ0, hx₀eq]
        nlinarith
  exact classical_of_eq_mul hset hφ hφ2 hw_cont (s := k) fun x hx => by
    have := hzero x hx
    linarith

end ReactionDiffusionLib.LamLou.Internal.Comparison

end
