/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.SepMain
public import ReactionDiffusionLib.LamLou.Internal.Ch02Thm.FreqIdentity
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
public import Mathlib.Topology.MetricSpace.Holder
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem225If
import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.Rem2215Le
import ReactionDiffusionLib.LamLou.Ch01.Thm1_3_6
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.TimeAverage
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.TimeInt

/-!
# Lam–Lou, Theorem 2.2.13 (internal)

Lam–Lou, Theorem 2.2.13 (p. 45), for `λ(τ)` the principal eigenvalue of
`∂_t u − Δu − c(x, τ t) u = λ u` with period `1/τ` and zero Neumann condition:

* `λ` is nondecreasing on `(0, ∞)` (`Ch02Adj2.monotoneOn_lam_freq`);
* (i) if `c = ĉ(x) + g(t)`, then `λ(τ) = μ₁` for all `τ` (`lam_eq_of_split`): after the change
  of variable `t ↦ τ t` (`Ch02Freq.principal_freq_rescale`), the equality case of Lemma 2.2.5
  (`Ch02Reg.lem_2_2_5_if`: explicit eigenfunction `e^{∫_0^t g} ψ₁(x)` and item 4 of the
  principal eigenvalue) gives `τ⁻¹ λ(τ) = τ⁻¹ μ₁`; this replaces the book's time-independence of
  `U_τ = e^{−τ⁻¹ ∫_0^t g} u_τ` by uniqueness;
* (ii) otherwise `λ'(τ) > 0` (`hasDerivAt_lam_pos`): by identity (2.32)
  (`exists_hasDerivAt_lam_freq_eq`) `λ'(τ₀) = 0` forces `∫∫ φ ψ |∇ log(ψ/φ)|² = 0`, and the
  separation argument (`sep_of_integral_eq_zero`) then writes `c = ĉ(x) + g(t)`.

For `N = 0` the domain is a point and `c` always has the form `ĉ(x) + g(t)`.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Thm

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- Scaling a Hölder function by a constant. -/
theorem holderOnWith_const_mul {X : Type*} [PseudoEMetricSpace X] {K r : ℝ≥0} {f : X → ℝ}
    {s : Set X} (h : HolderOnWith K r f s) (a : ℝ) :
    HolderOnWith (‖a‖₊ * K) r (fun x => a * f x) s := fun x hx y hy => by
  have e : edist (a * f x) (a * f y) = ‖a‖₊ * edist (f x) (f y) := by
    rw [← smul_eq_mul, ← smul_eq_mul, edist_smul₀, ENNReal.smul_def, smul_eq_mul]
  rw [e, ENNReal.coe_mul, mul_assoc]
  gcongr
  exact h x hx y hy

/-- **Theorem 2.2.13 (i)**: if `c = ĉ(x) + g(t)`, then `λ(τ) = μ₁` for every `τ > 0`. -/
theorem lam_eq_of_split {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) {mu1 : ℝ}
    (hmu1 : IsObliquePrincipalEigenvalue Ω (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (fun x => -inwardUnitNormal Ω x) 0 mu1)
    (hsplit : ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t)
    {τ : ℝ} (hτ : 0 < τ) : lam τ = mu1 := by
  obtain ⟨K, hK⟩ := hc
  obtain ⟨g, -, hg⟩ := hsplit
  have hτi : 0 < τ⁻¹ := inv_pos.2 hτ
  set c' : E × ℝ → ℝ := fun X => τ⁻¹ * c X with hc'
  have hP : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => τ⁻¹ • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c'
      (fun X => -inwardUnitNormal Ω X.1) 0 (τ⁻¹ * lam τ) :=
    Ch02Freq.principal_freq_rescale hΩ.isOpen hτ (hlam τ hτ)
  have hK' : HolderOnWith (‖τ⁻¹‖₊ * K) α c' (closure Ω ×ˢ Set.univ) :=
    holderOnWith_const_mul hK τ⁻¹
  have hcU : ContinuousOn c' (closure Ω ×ˢ univ) := hK'.continuousOn hα
  have hcc : ContinuousOn c' (closure Ω ×ˢ Icc 0 1) :=
    hcU.mono (prod_mono subset_rfl (subset_univ _))
  have hĉc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c' (x, t)) (closure Ω) :=
    Ch02Reg.continuousOn_timeInt hΩ.isBounded.isCompact_closure hcc
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
    SmallDiffusion.ell_smul_one hτi, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  have hint : ∀ x : E, ∫ s in (0 : ℝ)..1, c' (x, s) = τ⁻¹ * ∫ s in (0 : ℝ)..1, c (x, s) :=
    fun x => intervalIntegral.integral_const_mul _ _
  have hind : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t : ℝ,
      c' (x, t) - (∫ s in (0 : ℝ)..1, c' (x, s)) = c' (y, t) - ∫ s in (0 : ℝ)..1, c' (y, s) := by
    intro x hx y hy t
    rw [hint, hint]
    simp only [hc']
    rw [hg x hx t, hg y hy t]
    ring
  have heq := lem_2_2_5_if hΩ hα ⟨_, hK'⟩ hP hμ hind
  obtain ⟨ψ, hψ, hψpos, -⟩ := hmu1
  obtain ⟨-, -, -, -, -, -, h4⟩ := hμ
  have hψ' := Ch02Freq.obliqueStrong_smul (s := τ⁻¹)
    (c' := fun x => ∫ t in (0 : ℝ)..1, c' (x, t)) (f' := fun x => (τ⁻¹ * mu1) * ψ x) hψ
    (fun x => hint x) (fun x => by ring)
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  have hμe : τ⁻¹ * mu1 = μ := h4 _ ψ hψ' (fun x hx => (hψpos x hx).le)
    ⟨x₀, hx₀, (hψpos x₀ (subset_closure hx₀)).ne'⟩
  rw [← hμe] at heq
  exact mul_left_cancel₀ hτi.ne' heq

/-- **Theorem 2.2.13 (i)**, the form of the statement. -/
theorem lam_const_of_split {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    {α : ℝ≥0} (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ))
    (hsplit : ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) :
    ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → 0 < τ₂ → lam τ₁ = lam τ₂ := by
  obtain ⟨K, hK⟩ := hc
  have hĉc : ContinuousOn (fun x => ∫ t in (0 : ℝ)..1, c (x, t)) (closure Ω) :=
    (Ch02Qual.holderOnWith_timeAvg hα hK).continuousOn hα
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  obtain ⟨μ, hμ⟩ := lamlou_thm_1_3_6 ⟨hΩ, continuousOn_const, continuousOn_const, hĉc,
    SmallDiffusion.ell_smul_one one_pos, SmallDiffusion.inner_normal_pos hΩ, fun _ _ => le_rfl⟩
    ⟨Ln, hLn⟩ ⟨0, (LipschitzWith.const (0 : ℝ)).lipschitzOnWith⟩
  simp only [one_smul] at hμ
  intro τ₁ τ₂ h₁ h₂
  rw [lam_eq_of_split hΩ hα ⟨K, hK⟩ hlam hμ hsplit h₁,
    lam_eq_of_split hΩ hα ⟨K, hK⟩ hlam hμ hsplit h₂]

/-- From the separation identity on `(0, 1)` to `c = ĉ(x) + g(t)` on `Ω × ℝ`. -/
theorem split_of_sep {Ω : Set E} {c : E × ℝ → ℝ} (hcU : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) (hne : Ω.Nonempty)
    (hsep : ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ t ∈ Ioo (0 : ℝ) 1,
      c (x, t) - c (y, t) = c (x, 1 / 2) - c (y, 1 / 2)) :
    ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hsl : ∀ x ∈ closure Ω, Continuous fun t => c (x, t) := fun x hx =>
    continuousOn_univ.1 (hcU.comp (continuousOn_const.prodMk continuousOn_id)
      fun t _ => ⟨hx, mem_univ t⟩)
  -- the identity for all `t`
  have hall : ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) - c (x₀, t) = c (x, 1 / 2) - c (x₀, 1 / 2) := by
    intro x hx t
    set H : ℝ → ℝ := fun s => c (x, s) - c (x₀, s) - (c (x, 1 / 2) - c (x₀, 1 / 2)) with hH
    have hHc : Continuous H :=
      ((hsl x (subset_closure hx)).sub (hsl x₀ (subset_closure hx₀))).sub continuous_const
    have hIoo0 : EqOn H 0 (Ioo 0 1) := fun s hs => by
      simp only [hH, Pi.zero_apply, hsep x hx x₀ hx₀ s hs, sub_self]
    have hIcc0 : EqOn H 0 (Icc 0 1) := hIoo0.of_subset_closure hHc.continuousOn
      continuousOn_const Ioo_subset_Icc_self (by rw [closure_Ioo zero_ne_one])
    have hper : Function.Periodic H 1 := fun s => by
      simp only [hH]
      rw [hcper x (subset_closure hx), hcper x₀ (subset_closure hx₀)]
    have h1 := hper.sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one, ← Int.fract] at h1
    have h2 := hIcc0 ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
    rw [h1] at h2
    simp only [hH, Pi.zero_apply] at h2
    linarith
  refine ⟨fun t => c (x₀, t) - ∫ s in (0 : ℝ)..1, c (x₀, s), fun t => by
    simp only [hcper x₀ (subset_closure hx₀)], fun x hx t => ?_⟩
  have hint : (∫ s in (0 : ℝ)..1, c (x, s)) - ∫ s in (0 : ℝ)..1, c (x₀, s) =
      c (x, 1 / 2) - c (x₀, 1 / 2) := by
    rw [← intervalIntegral.integral_sub ((hsl x (subset_closure hx)).intervalIntegrable 0 1)
      ((hsl x₀ (subset_closure hx₀)).intervalIntegrable 0 1)]
    rw [intervalIntegral.integral_congr (g := fun _ => c (x, 1 / 2) - c (x₀, 1 / 2))
      fun s _ => hall x hx s]
    simp
  have := hall x hx t
  linarith

/-- **Theorem 2.2.13 (ii)**: if `c` is not of the form `ĉ(x) + g(t)`, then `λ'(τ) > 0`. -/
theorem hasDerivAt_lam_pos (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c : E × ℝ → ℝ} (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ))
    (hns : ¬ ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
      ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t)
    {τ₀ : ℝ} (hτ₀ : 0 < τ₀) : ∃ D : ℝ, 0 < D ∧ HasDerivAt lam D τ₀ := by
  obtain ⟨φ, ψ, Dφ, Dψ, φxx, ψxx, φt, ψt, D, hφD, hψD, hφpos, hψpos, hφeq, hψeq, hder, hid⟩ :=
    exists_hasDerivAt_lam_freq_eq hN hΩ hc hcper hlam hτ₀
  refine ⟨D, ?_, hder⟩
  have hcc : ContinuousOn c (closure Ω ×ˢ Icc 0 1) :=
    hc.mono (prod_mono subset_rfl (subset_univ _))
  set I := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X with hI
  set S := ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1,
    φ X * ψ X * ∑ i, (Dwlogq φ ψ Dφ Dψ X (EuclideanSpace.single i 1)) ^ 2 with hSdef
  have hIpos : 0 < I := integral_pos_of_pos hΩ (hφD.cont.mul hψD.cont) fun X hX =>
    mul_pos (hφpos X hX) (hψpos X hX)
  have hS0 : 0 ≤ S := setIntegral_nonneg hφD.measurableSet fun X hX => by
    have hXc : X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1 := ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    exact mul_nonneg (mul_pos (hφpos X hXc) (hψpos X hXc)).le
      (Finset.sum_nonneg fun i _ => sq_nonneg _)
  rcases hS0.lt_or_eq with hSpos | hS
  · have h2 : 0 < D * I := by
      rw [hid]; exact mul_pos (inv_pos.2 (by linarith)) hSpos
    exact pos_of_mul_pos_left h2 hIpos.le
  · exfalso
    refine hns (split_of_sep hc hcper hΩ.nonempty fun x hx y hy t ht => ?_)
    have h := sep_of_integral_eq_zero (c := fun X => τ₀⁻¹ * c X) hΩ hφD hψD hφpos hψpos
      (continuousOn_const.mul hcc) hφeq hψeq hS.symm x hx y hy t ht
    have hτi : τ₀⁻¹ ≠ 0 := inv_ne_zero hτ₀.ne'
    have h' : τ₀⁻¹ * ((c (x, t) - c (y, t)) - (c (x, 1 / 2) - c (y, 1 / 2))) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h' with h0 | h0
    · exact absurd h0 hτi
    · linarith

/-- **Lam–Lou, Theorem 2.2.13** (internal form of the statement). -/
theorem thm_2_2_13 {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ} {α : ℝ≥0}
    (hα : 0 < α) (hc : ∃ K : ℝ≥0, HolderOnWith K α c (closure Ω ×ˢ Set.univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t))
    {lam : ℝ → ℝ}
    (hlam : ∀ τ : ℝ, 0 < τ → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ)
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ * X.2))
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam τ)) :
    MonotoneOn lam (Set.Ioi 0) ∧
      ((∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
          ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) →
        ∀ τ₁ τ₂ : ℝ, 0 < τ₁ → 0 < τ₂ → lam τ₁ = lam τ₂) ∧
      ((¬ ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
          ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t) →
        ∀ τ : ℝ, 0 < τ → ∃ D : ℝ, 0 < D ∧ HasDerivAt lam D τ) := by
  obtain ⟨K, hK⟩ := hc
  have hcU : ContinuousOn c (closure Ω ×ˢ univ) := hK.continuousOn hα
  have hi := lam_const_of_split hΩ hα ⟨K, hK⟩ hlam
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · -- `N = 0`: `Ω` is a point, so `c` always splits
    subst hN0
    have hsplit : ∃ g : ℝ → ℝ, (∀ t : ℝ, g (t + 1) = g t) ∧
        ∀ x ∈ Ω, ∀ t : ℝ, c (x, t) = (∫ s in (0 : ℝ)..1, c (x, s)) + g t := by
      obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
      refine ⟨fun t => c (x₀, t) - ∫ s in (0 : ℝ)..1, c (x₀, s), fun t => by
        simp only [hcper x₀ (subset_closure hx₀)], fun x _ t => ?_⟩
      rw [Subsingleton.elim x x₀]
      ring
    refine ⟨fun τ₁ h₁ τ₂ h₂ _ => (hi hsplit τ₁ τ₂ h₁ h₂).le, hi, fun h => absurd hsplit h⟩
  · exact ⟨monotoneOn_lam_freq hN hΩ hcU hcper hlam, hi,
      fun hns τ hτ => hasDerivAt_lam_pos hN hΩ hcU hcper hlam hns hτ⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Thm

end
