/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.ParamDependence.ZeroFlux
import Mathlib.Algebra.QuadraticDiscriminant
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakCalculus

/-!
# The limit (1.51) of the Neumann principal eigenvalue as `d → ∞`, relative to Poincaré

Lam–Lou, Proposition 1.3.19 (p. 26): "(1.51) `lim_{d→∞} μ_1 = −(1/|Ω|) ∫_Ω c`". The book proves
it by compactness (`φ_1 → 1` in `C(Ω̄)`). This file gives a quantitative argument from Green's
identity (`neumannGreen_of_isSmoothConnectedDomain`) and the Poincaré–Wirtinger inequality
`∫_Ω (u − ū)² ≤ C ∫_Ω |∇u|²` (`PoincareWirtinger`, an explicit hypothesis here):
* `d ∫_Ω |∇φ|² = ∫_Ω (c + μ) φ² ≤ 2B ∫_Ω φ²`, `B = sup_Ω |c|` (Green with `g = φ`);
* hence `∫_Ω (φ − φ̄)² ≤ (2BC/d) ∫_Ω φ²`, and with (1.53) and Cauchy–Schwarz,
  `(μ + (1/|Ω|) ∫_Ω c)² ≤ 4B³C/d` for `d ≥ 4BC`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.PoincareWirtinger`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.energy_of_neumann_eigen`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.sq_add_average_le`
* `ReactionDiffusionLib.LamLou.Internal.ParamDependence.tendsto_atTop_1_51_of_poincare`
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.ParamDependence

open MeasureTheory Filter Set Topology TauCeti.PDE ReactionDiffusionLib.GilbargTrudinger
open scoped NNReal ENNReal

variable {N : ℕ}

/-- **The Poincaré–Wirtinger inequality** on `Ω` with constant `C`, for the functions of the
strong theory (in `W^{2,q}(Ω)` for all `1 < q < ∞`, continuous with continuous gradient on `Ω̄`):
`∫_Ω (u − ū)² ≤ C ∫_Ω |∇u|²`, `ū = (1/|Ω|) ∫_Ω u`. It holds on every bounded connected domain
with smooth boundary; here it is an explicit hypothesis. -/
@[expose] def PoincareWirtinger (Ω : Set (EuclideanSpace ℝ (Fin N))) (C : ℝ) : Prop :=
  ∀ (u : EuclideanSpace ℝ (Fin N) → ℝ) (Du : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
    (D2u : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
    (∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u) →
    ContinuousOn u (closure Ω) → (∀ i, ContinuousOn (Du i) (closure Ω)) →
    ∫ x in Ω, (u x - ⨍ y in Ω, u y) ^ 2 ≤ C * ∫ x in Ω, ∑ i, (Du i x) ^ 2

/-- **Cauchy–Schwarz** for set integrals, from the discriminant of `t ↦ ∫ (t f − g)²`. -/
theorem sq_setIntegral_mul_le {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {f g : EuclideanSpace ℝ (Fin N) → ℝ} (hf2 : IntegrableOn (fun x => f x ^ 2) Ω)
    (hg2 : IntegrableOn (fun x => g x ^ 2) Ω) (hfg : IntegrableOn (fun x => f x * g x) Ω) :
    (∫ x in Ω, f x * g x) ^ 2 ≤ (∫ x in Ω, f x ^ 2) * ∫ x in Ω, g x ^ 2 := by
  have h : ∀ t : ℝ, 0 ≤ (∫ x in Ω, f x ^ 2) * (t * t) + (-2 * ∫ x in Ω, f x * g x) * t +
      ∫ x in Ω, g x ^ 2 := by
    intro t
    have h0 : 0 ≤ ∫ x in Ω, (t * f x - g x) ^ 2 := integral_nonneg fun x => sq_nonneg _
    have e : ∀ x, (t * f x - g x) ^ 2 =
        ((t * t) * f x ^ 2 + (-2 * t) * (f x * g x)) + g x ^ 2 := fun x => by ring
    simp_rw [e] at h0
    have i1 : IntegrableOn (fun x => (t * t) * f x ^ 2) Ω := hf2.const_mul _
    have i2 : IntegrableOn (fun x => (-2 * t) * (f x * g x)) Ω := hfg.const_mul _
    have i3 : IntegrableOn (fun x => (t * t) * f x ^ 2 + (-2 * t) * (f x * g x)) Ω := i1.add i2
    rw [integral_add i3 hg2, integral_add i1 i2, integral_const_mul,
      integral_const_mul] at h0
    linarith
  have := discrim_le_zero h
  rw [discrim] at this
  nlinarith

/-- `c F` is integrable on `Ω` if `c` is continuous and bounded on `Ω` and `F` is integrable on
`Ω`. -/
theorem integrableOn_mul_of_bdd' {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    {c F : EuclideanSpace ℝ (Fin N) → ℝ} (hcc : ContinuousOn c Ω)
    (hcb : Bornology.IsBounded (c '' Ω)) (hF : IntegrableOn F Ω) :
    IntegrableOn (fun x => c x * F x) Ω := by
  obtain ⟨B, hB⟩ := hcb.exists_norm_le
  exact Integrable.bdd_mul hF
    (hcc.aestronglyMeasurable hΩ.measurableSet)
    ((ae_restrict_iff' hΩ.measurableSet).2
      (Eventually.of_forall fun x hx => hB _ (mem_image_of_mem c hx)))

/-- `c F` is integrable on `Ω` if `c` is continuous and bounded on `Ω` and `F` is continuous on
`Ω̄` (`Ω` open and bounded). -/
theorem integrableOn_mul_of_bdd {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {c F : EuclideanSpace ℝ (Fin N) → ℝ} (hcc : ContinuousOn c Ω)
    (hcb : Bornology.IsBounded (c '' Ω)) (hF : ContinuousOn F (closure Ω)) :
    IntegrableOn (fun x => c x * F x) Ω :=
  integrableOn_mul_of_bdd' hΩ hcc hcb (integrableOn_of_continuousOn_closure hΩb hF)

section Eigen

variable {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
  {d μ : ℝ} {c φ : EuclideanSpace ℝ (Fin N) → ℝ} {Dφ : Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
  {D2φ : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ}
  (hφc : ContinuousOn φ (closure Ω))
  (hW : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q φ Dφ D2φ)
  (hDc : ∀ i, ContinuousOn (Dφ i) (closure Ω))
  (hL : ∀ᵐ x ∂(volume.restrict Ω), -(d * ∑ i, D2φ i i x + c x * φ x) = μ * φ x)
  (hB : ∀ x ∈ frontier Ω, ∑ i, inwardUnitNormal Ω x i * Dφ i x = 0)
  (hcc : ContinuousOn c Ω) (hcb : Bornology.IsBounded (c '' Ω))

include hΩ hΩb hφc hW hDc hL hB hcc hcb in
/-- **The energy identity** `d ∫_Ω |∇φ|² = ∫_Ω (c + μ) φ²` (Green's identity with `g = φ`). -/
theorem energy_of_neumann_eigen (hG : NeumannGreen Ω) :
    d * ∫ x in Ω, ∑ i, (Dφ i x) ^ 2 = ∫ x in Ω, (c x + μ) * φ x ^ 2 := by
  have hgr := hG φ φ Dφ Dφ D2φ D2φ hW hφc hDc hB hW hφc hDc
  have hi1 := integrableOn_mul_laplacian hΩ hΩb hW hφc
  have hi2 : IntegrableOn (fun x => c x * φ x ^ 2) Ω :=
    integrableOn_mul_of_bdd hΩ hΩb hcc hcb (hφc.pow 2)
  have hi3 : IntegrableOn (fun x => φ x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hφc.pow 2)
  have hae : ∀ᵐ x ∂(volume.restrict Ω),
      -(d * (φ x * ∑ i, D2φ i i x)) - c x * φ x ^ 2 = μ * φ x ^ 2 := by
    filter_upwards [hL] with x hx
    have : μ * φ x ^ 2 = φ x * (μ * φ x) := by ring
    rw [this, ← hx]
    ring
  have h := integral_congr_ae hae
  have hi4 : IntegrableOn (fun x => -(d * (φ x * ∑ i, D2φ i i x))) Ω := (hi1.const_mul d).neg
  rw [integral_sub hi4 hi2, integral_neg, integral_const_mul,
    integral_const_mul, hgr] at h
  have e : ∫ x in Ω, (c x + μ) * φ x ^ 2 =
      (∫ x in Ω, c x * φ x ^ 2) + μ * ∫ x in Ω, φ x ^ 2 := by
    have hi5 : IntegrableOn (fun x => μ * φ x ^ 2) Ω := hi3.const_mul μ
    rw [← integral_const_mul, ← integral_add hi2 hi5]
    congr 1
    ext x
    ring
  have e2 : ∫ x in Ω, ∑ i, Dφ i x * Dφ i x = ∫ x in Ω, ∑ i, (Dφ i x) ^ 2 := by
    congr 1
    ext x
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← e2]
  linear_combination h

end Eigen

/-- **Quantitative (1.51).** If `p^0 ≡ 0`, `|c| ≤ B` on `Ω`, the Poincaré–Wirtinger inequality
holds with constant `C ≥ 0` and `d ≥ 4BC`, then every principal eigenvalue `μ` of (1.37)
satisfies `(μ + (1/|Ω|) ∫_Ω c)² ≤ 4 B³ C / d`. -/
theorem sq_add_average_le {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {B : ℝ} (hBc : ∀ x ∈ Ω, |c x| ≤ B) {C : ℝ} (hC : 0 ≤ C) (hPW : PoincareWirtinger Ω C)
    {d : ℝ} (hd : 0 < d) (hdC : 4 * B * C ≤ d) {μ : ℝ}
    (hμ : IsObliquePrincipalEigenvalue Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c
      (fun x => -inwardUnitNormal Ω x) 0 μ) :
    (μ + ⨍ x in Ω, c x) ^ 2 ≤ 4 * B ^ 3 * C / d := by
  have hG := neumannGreen_of_isSmoothConnectedDomain hΩ
  obtain ⟨hlow, hup⟩ := bounds_1_49_of_neumannGreen hΩ hα hc hG hd hμ
  obtain ⟨φ, Dφ, D2φ, hφc, hpos, hW, hDc, hL, hB⟩ := exists_neumann_eigenData hμ
  obtain ⟨hΩs, hΩc⟩ := isSmoothConnectedDomain_iff.1 hΩ
  have hΩo : IsOpen Ω := hΩs.isOpen
  have hΩb : Bornology.IsBounded Ω := hΩs.isBounded
  have hne : Ω.Nonempty := hΩc.nonempty
  obtain ⟨K, hK⟩ := hc
  have hcc : ContinuousOn c Ω := hK.continuousOn hα
  have hcb := isBounded_image_of_holderOnWith hΩb hK
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hBc _ hne.some_mem)
  set V := volume.real Ω with hVdef
  have hV : 0 < V := by
    rw [hVdef, measureReal_def]
    exact ENNReal.toReal_pos (hΩo.measure_pos volume hne).ne' hΩb.measure_lt_top.ne
  -- integrability
  have iφ : IntegrableOn φ Ω := integrableOn_of_continuousOn_closure hΩb hφc
  have iφ2 : IntegrableOn (fun x => φ x ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hΩb (hφc.pow 2)
  have ic : IntegrableOn c Ω := by
    simpa using integrableOn_mul_of_bdd hΩo hΩb hcc hcb (F := fun _ => (1 : ℝ))
      continuousOn_const
  have icφ : IntegrableOn (fun x => c x * φ x) Ω := integrableOn_mul_of_bdd hΩo hΩb hcc hcb hφc
  have ic2 : IntegrableOn (fun x => c x ^ 2) Ω := by
    simpa [sq] using integrableOn_mul_of_bdd' hΩo hcc hcb ic
  set m := ⨍ y in Ω, φ y with hmdef
  have hm : m = V⁻¹ * ∫ x in Ω, φ x := by rw [hmdef, setAverage_eq, smul_eq_mul]
  have hI : ∫ x in Ω, φ x = m * V := by rw [hm]; field_simp
  have hIpos : 0 < ∫ x in Ω, φ x := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩo.measurableSet).2
        (Eventually.of_forall fun x hx => (hpos x (subset_closure hx)).le)) iφ]
    rw [inter_eq_right.2 fun x hx => (hpos x (subset_closure hx)).ne']
    exact hΩo.measure_pos volume hne
  have hmpos : 0 < m := by rw [hm]; positivity
  -- (1.53) and the energy identity
  have h53 := integral_eq_of_neumann_eigen hΩo hΩb hφc hW hDc hL hB hcc hcb hG
  have hen := energy_of_neumann_eigen hΩo hΩb hφc hW hDc hL hB hcc hcb hG
  -- `μ ≤ B`, hence `c + μ ≤ 2B` on `Ω`
  have hav : -B ≤ ⨍ x in Ω, c x := by
    rw [setAverage_eq, smul_eq_mul]
    have h1 : ∫ _ in Ω, (-B) ≤ ∫ x in Ω, c x :=
      setIntegral_mono_on (integrableOn_const hΩb.measure_lt_top.ne) ic hΩo.measurableSet
        fun x hx => by linarith [neg_abs_le (c x), hBc x hx]
    rw [setIntegral_const, smul_eq_mul] at h1
    rw [le_inv_mul_iff₀ hV]
    linarith
  have hen2 : d * ∫ x in Ω, ∑ i, (Dφ i x) ^ 2 ≤ 2 * B * ∫ x in Ω, φ x ^ 2 := by
    rw [hen, ← integral_const_mul]
    refine setIntegral_mono_on ?_ (iφ2.const_mul _) hΩo.measurableSet fun x hx =>
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self (c x), hBc x hx]) (sq_nonneg _)
    have e : (fun x => (c x + μ) * φ x ^ 2) = fun x => c x * φ x ^ 2 + μ * φ x ^ 2 := by
      ext x
      ring
    rw [e]
    exact (integrableOn_mul_of_bdd hΩo hΩb hcc hcb (hφc.pow 2)).add (iφ2.const_mul μ)
  -- Poincaré–Wirtinger
  have hpw := hPW φ Dφ D2φ hW hφc hDc
  have iR : IntegrableOn (fun x => (φ x - m) ^ 2) Ω :=
    integrableOn_of_continuousOn_closure hΩb ((hφc.sub continuousOn_const).pow 2)
  have hR2 : ∫ x in Ω, (φ x - m) ^ 2 = (∫ x in Ω, φ x ^ 2) - m ^ 2 * V := by
    have e : (fun x => (φ x - m) ^ 2) = fun x => (φ x ^ 2 + (-2 * m) * φ x) + m ^ 2 := by
      ext x
      ring
    have i1 : IntegrableOn (fun x => (-2 * m) * φ x) Ω := iφ.const_mul _
    have i2 : IntegrableOn (fun x => φ x ^ 2 + (-2 * m) * φ x) Ω := iφ2.add i1
    rw [e, integral_add i2 (integrableOn_const hΩb.measure_lt_top.ne),
      integral_add iφ2 i1, integral_const_mul, setIntegral_const, smul_eq_mul, hI]
    ring
  have hR0 : 0 ≤ ∫ x in Ω, (φ x - m) ^ 2 := integral_nonneg fun x => sq_nonneg _
  -- the cross term
  have icr : IntegrableOn (fun x => c x * (φ x - m)) Ω :=
    integrableOn_mul_of_bdd hΩo hΩb hcc hcb (hφc.sub continuousOn_const)
  have hIcr : ∫ x in Ω, c x * (φ x - m) =
      -((μ + ⨍ x in Ω, c x) * m * V) := by
    have e : (fun x => c x * (φ x - m)) = fun x => c x * φ x + (-m) * c x := by
      ext x
      ring
    have i3 : IntegrableOn (fun x => (-m) * c x) Ω := ic.const_mul _
    rw [e, integral_add icφ i3, integral_const_mul, setAverage_eq, smul_eq_mul, ← hVdef]
    have h53' : μ * (m * V) = -∫ x in Ω, c x * φ x := by rw [← hI]; exact h53
    have hVV : V⁻¹ * V = 1 := inv_mul_cancel₀ hV.ne'
    linear_combination h53' + (m * ∫ x in Ω, c x) * hVV
  have hcs := sq_setIntegral_mul_le ic2 iR icr
  have hIc2 : ∫ x in Ω, c x ^ 2 ≤ B ^ 2 * V := by
    have h1 : ∫ x in Ω, c x ^ 2 ≤ ∫ _ in Ω, B ^ 2 :=
      setIntegral_mono_on ic2 (integrableOn_const hΩb.measure_lt_top.ne) hΩo.measurableSet
        fun x hx => by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hBc x hx) 2
    rw [setIntegral_const, smul_eq_mul] at h1
    linarith
  -- the algebra
  set a := μ + ⨍ x in Ω, c x
  set R := ∫ x in Ω, (φ x - m) ^ 2
  set G := ∫ x in Ω, ∑ i, (Dφ i x) ^ 2
  set I2 := ∫ x in Ω, φ x ^ 2
  have hG : G ≤ 2 * B * I2 / d := by rw [le_div_iff₀ hd]; linarith
  have hRle : R ≤ (2 * B * C / d) * (R + m ^ 2 * V) := by
    have : I2 = R + m ^ 2 * V := by rw [hR2]; ring
    calc R ≤ C * G := hpw
      _ ≤ C * (2 * B * I2 / d) := mul_le_mul_of_nonneg_left hG hC
      _ = (2 * B * C / d) * (R + m ^ 2 * V) := by rw [this]; ring
  have hε : 2 * B * C / d ≤ 1 / 2 := by
    rw [div_le_iff₀ hd]
    linarith
  have hεn : 0 ≤ 2 * B * C / d := by positivity
  have hRfin : R ≤ (4 * B * C / d) * (m ^ 2 * V) := by
    have hmV : 0 ≤ m ^ 2 * V := by positivity
    have h1 : R * (1 - 2 * B * C / d) ≤ (2 * B * C / d) * (m ^ 2 * V) := by nlinarith
    have h2 : R / 2 ≤ R * (1 - 2 * B * C / d) := by nlinarith
    have : 4 * B * C / d = 2 * (2 * B * C / d) := by ring
    rw [this]
    nlinarith
  have hmain : a ^ 2 * (m ^ 2 * V ^ 2) ≤ (4 * B ^ 3 * C / d) * (m ^ 2 * V ^ 2) := by
    have e1 : a ^ 2 * (m ^ 2 * V ^ 2) = (∫ x in Ω, c x * (φ x - m)) ^ 2 := by
      rw [hIcr]
      ring
    rw [e1]
    calc (∫ x in Ω, c x * (φ x - m)) ^ 2 ≤ (∫ x in Ω, c x ^ 2) * R := hcs
      _ ≤ (B ^ 2 * V) * ((4 * B * C / d) * (m ^ 2 * V)) :=
          mul_le_mul hIc2 hRfin hR0 (by positivity)
      _ = (4 * B ^ 3 * C / d) * (m ^ 2 * V ^ 2) := by ring
  exact le_of_mul_le_mul_right hmain (by positivity)

/-- **Lam–Lou, (1.51)** (Proposition 1.3.19, p. 26), relative to the Poincaré–Wirtinger
inequality: if `p^0 ≡ 0` and `μ_1(d)` is the principal eigenvalue of (1.37) for every `d > 0`,
then `μ_1(d) → −(1/|Ω|) ∫_Ω c` as `d → ∞`. -/
theorem tendsto_atTop_1_51_of_poincare {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    {C : ℝ} (hC : 0 ≤ C) (hPW : PoincareWirtinger Ω C) (μ1 : ℝ → ℝ)
    (hμ1 : ∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d)) :
    Tendsto μ1 atTop (𝓝 (-⨍ x in Ω, c x)) := by
  obtain ⟨hΩs, -⟩ := isSmoothConnectedDomain_iff.1 hΩ
  obtain ⟨K, hK⟩ := hc
  obtain ⟨B, hB⟩ := (isBounded_image_of_holderOnWith hΩs.isBounded hK).exists_norm_le
  have hBc : ∀ x ∈ Ω, |c x| ≤ B := fun x hx => by
    simpa [Real.norm_eq_abs] using hB _ (mem_image_of_mem c hx)
  set A := ⨍ x in Ω, c x
  have key : ∀ᶠ d in atTop, (μ1 d + A) ^ 2 ≤ 4 * B ^ 3 * C / d :=
    (eventually_ge_atTop (max (4 * B * C) 1)).mono fun d hd => by
      have hd1 : (1 : ℝ) ≤ d := (le_max_right _ _).trans hd
      exact sq_add_average_le hΩ hα ⟨K, hK⟩ hBc hC hPW (by linarith)
        ((le_max_left _ _).trans hd) (hμ1 d (by linarith))
  have hlim : Tendsto (fun d : ℝ => 4 * B ^ 3 * C / d) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hsq : Tendsto (fun d => (μ1 d + A) ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun d => sq_nonneg _) key
  have habs : Tendsto (fun d => |μ1 d + A|) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs] using this
  have h0 : Tendsto (fun d => μ1 d + A) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero).2 (by simpa [Real.norm_eq_abs] using habs)
  have := h0.sub_const A
  simpa using this

/-- **Lam–Lou, (1.49)** (Proposition 1.3.19, p. 26), unconditionally: if `p^0 ≡ 0`, every
principal eigenvalue `μ` of (1.37) satisfies `− max_{Ω̄} c ≤ μ ≤ −(1/|Ω|) ∫_Ω c`. -/
theorem bounds_1_49 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω) :
    ∀ d : ℝ, 0 < d → ∀ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0 μ →
        -sSup (c '' Ω) ≤ μ ∧ μ ≤ -⨍ x in Ω, c x :=
  fun _ hd _ hμ =>
    bounds_1_49_of_neumannGreen hΩ hα hc (neumannGreen_of_isSmoothConnectedDomain hΩ) hd hμ

/-- **The first two assertions of Lam–Lou, Proposition 1.3.19**, in the form of
`lamlou_prop_1_3_19`: (1.49) is proved; (1.50) is taken from Proposition 1.3.16 at `p^0 = 0`
(hypothesis `h116`, the second conjunct of `lamlou_prop_1_3_16`; `zero_p0_regular` supplies its
`p^0` hypotheses); (1.51) is proved relative to the Poincaré–Wirtinger inequality. -/
theorem prop_1_3_19_first_two_of {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩ : IsSmoothConnectedDomain Ω) {α : ℝ≥0} (hα : 0 < α)
    {c : EuclideanSpace ℝ (Fin N) → ℝ} (hc : ∃ K : ℝ≥0, HolderOnWith K α c Ω)
    (h116 : ∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d)) → Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))))
    {C : ℝ} (hC : 0 ≤ C) (hPW : PoincareWirtinger Ω C) :
    (∀ d : ℝ, 0 < d → ∀ μ : ℝ, IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0 μ →
        -sSup (c '' Ω) ≤ μ ∧ μ ≤ -⨍ x in Ω, c x) ∧
    (∀ μ1 : ℝ → ℝ, (∀ d : ℝ, 0 < d → IsObliquePrincipalEigenvalue Ω
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun x => -inwardUnitNormal Ω x) 0
      (μ1 d)) →
        Tendsto μ1 (𝓝[>] 0) (𝓝 (-sSup (c '' Ω))) ∧
          Tendsto μ1 atTop (𝓝 (-⨍ x in Ω, c x))) :=
  ⟨bounds_1_49 hΩ hα hc, fun μ1 hμ1 =>
    ⟨h116 μ1 hμ1, tendsto_atTop_1_51_of_poincare hΩ hα hc hC hPW μ1 hμ1⟩⟩

end ReactionDiffusionLib.LamLou.Internal.ParamDependence

end
