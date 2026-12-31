/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.Main
public import ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep.SolAlg
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Time-independent coefficients: `φ` and `H` (Lam–Lou, Remark 4.2.3(i), internal)

For time-independent coefficients and a triple `(φ, ψ, H)` of Theorem 4.2.2 with the bounds of
Theorem 4.2.2(1):

* `phi_shift_eq`: `φ(·, t + s) = φ(·, t)` on `Ω̄`;
* `H_eq_H_zero`: `H(t) = H(0)` for every `t`.

Route (not the book's uniqueness argument): `w = g(t) φ(·, · + s)` with
`g(t) = exp ∫_{t₀}^t (H − H(· + s))` solves (4.23) with initial value `φ(·, t₀ + s)`
(`shift_floquet`, `timeWeight_solution`); exponential separation applied to `w − k φ`,
`k = ∫_Ω ψ(·, t₀) φ(·, t₀ + s)`, gives `|g(t) φ(·, t + s) − k φ(·, t)| ≤ C e^{−γ(t − t₀)}`; letting
`t₀ → −∞` the ratio `φ(·, t + s)/φ(·, t)` is constant on `Ω`, and `∫_Ω φ = 1` makes it `1`.
`H` is then read off the equation at a point of `Ω`.
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

open MeasureTheory Set Filter Topology TauCeti.PDE

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `divParabolicOp` only depends on the germ of the function at the point. -/
theorem divParabolicOp_congr (a : E × ℝ → Matrix (Fin N) (Fin N) ℝ) (b : E × ℝ → E)
    {θ ψ : E × ℝ → ℝ} {X : E × ℝ} (h : θ =ᶠ[𝓝 X] ψ) :
    divParabolicOp a b θ X = divParabolicOp a b ψ X := by
  have ht : (fun s => θ (X.1, s)) =ᶠ[𝓝 X.2] fun s => ψ (X.1, s) :=
    ((continuous_const.prodMk continuous_id).tendsto' X.2 X rfl).eventually h
  have hs : (fun y => θ (y, X.2)) =ᶠ[𝓝 X.1] fun y => ψ (y, X.2) :=
    ((continuous_id.prodMk continuous_const).tendsto' X.1 X rfl).eventually h
  have hD := hs.fderiv (𝕜 := ℝ)
  have h1 : ∀ i, fderiv ℝ (fun y => ∑ j, a (y, X.2) i j *
      fderiv ℝ (fun z => θ (z, X.2)) y (EuclideanSpace.single j 1)) X.1 =
      fderiv ℝ (fun y => ∑ j, a (y, X.2) i j *
        fderiv ℝ (fun z => ψ (z, X.2)) y (EuclideanSpace.single j 1)) X.1 := fun i => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hD] with y hy
    simp only [hy]
  have h2 : ∀ i, fderiv ℝ (fun y => b (y, X.2) i * θ (y, X.2)) X.1 =
      fderiv ℝ (fun y => b (y, X.2) i * ψ (y, X.2)) X.1 := fun i => by
    refine Filter.EventuallyEq.fderiv_eq ?_
    filter_upwards [hs] with y hy
    simp only [hy]
  simp only [divParabolicOp, ht.deriv_eq, h1, h2]

section

variable {β : ℝ} {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b : E × ℝ → E}
  {c p0 φ ψ : E × ℝ → ℝ} {H : ℝ → ℝ}

/-- **`φ` is time-independent** for time-independent coefficients. -/
theorem phi_shift_eq (hΩ : IsSmoothConnectedDomain Ω) (hβ : 0 < β ∧ β < 1)
    (hA : IsCoeffX β Ω a b c p0)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) (hHb : ∃ M : ℝ, ∀ t, |H t| ≤ M) {C1 : ℝ}
    (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1))
    (s t : ℝ) : ∀ x ∈ closure Ω, φ (x, t + s) = φ (x, t) := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hΩb : Bornology.IsBounded Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isBounded
  have hC10 : 0 < C1 := zero_lt_one.trans hC1
  obtain ⟨C2, γ, hC2, hγ, hES⟩ := exp_separation hΩ hβ hA h418 h419 hHb hC1 hbd
  have hHc : Continuous H := h418.2.1
  have hφc := h418.1.2.1
  have hψc := h419.1.2.1
  have hφs : ∀ τ, ContinuousOn (fun x => φ (x, τ)) (closure Ω) := fun τ =>
    Ch04Entropy.continuousOn_slice hφc (mem_univ τ)
  have hψs : ∀ τ, ContinuousOn (fun x => ψ (x, τ)) (closure Ω) := fun τ =>
    Ch04Entropy.continuousOn_slice hψc (mem_univ τ)
  have hb : ∀ x ∈ Ω, ∀ τ, (1 / C1 ≤ φ (x, τ) ∧ φ (x, τ) ≤ C1) ∧
      (1 / C1 ≤ ψ (x, τ) ∧ ψ (x, τ) ≤ C1) := fun x hx τ => hbd (x, τ) ⟨hx, mem_univ _⟩
  set B : ℝ := C1 + C1 ^ 2 * C1 with hB
  set K : ℝ := 4 * C1 ^ 5 * (C2 * B) with hK
  -- the estimate for a given `t₀`
  have hstep : ∀ t₀ : ℝ, t₀ < t → C2 * Real.exp (-γ * (t - t₀)) * B ≤ 1 / (2 * C1 ^ 3) →
      ∀ x ∈ Ω, ∀ y ∈ Ω, |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)| ≤
        K * Real.exp (-γ * (t - t₀)) := by
    intro t₀ ht₀ hsmall x hx y hy
    set h : ℝ → ℝ := fun r => H r - H (r + s) with hh
    have hhc : Continuous h := hHc.sub (hHc.comp (continuous_id.add continuous_const))
    set F : ℝ → ℝ := fun τ => ∫ r in t₀..τ, h r with hF
    have hFd : ∀ τ, HasDerivAt F (h τ) τ := fun τ =>
      (hhc.integral_hasStrictDerivAt t₀ τ).hasDerivAt
    have hFC : ContDiff ℝ 1 F := contDiff_one_iff_deriv.2
      ⟨fun τ => (hFd τ).differentiableAt, by
        rw [show deriv F = h from funext fun τ => (hFd τ).deriv]; exact hhc⟩
    set g : ℝ → ℝ := fun τ => Real.exp (F τ) with hg
    have hgC : ContDiff ℝ 1 g := Real.contDiff_exp.comp hFC
    have hg0 : g t₀ = 1 := by simp [hg, hF]
    have hgd : ∀ τ, deriv g τ = (H τ - H (τ + s)) * g τ := fun τ => by
      rw [((hFd τ).exp).deriv]
      simp only [hg, hh]
      ring
    have hw := timeWeight_solution (H' := H) hΩ hgC hg0 hgd
      (shift_floquet hΩ hat hp0t h418 s t₀) (hφs (t₀ + s))
    set k : ℝ := ∫ x in Ω, ψ (x, t₀) * φ (x, t₀ + s) with hk
    have hz := sub_floquet hΩ hA h418 hw k
    -- bounds on `k`
    have hint1 : IntegrableOn (fun x => ψ (x, t₀) * φ (x, t₀ + s)) Ω :=
      Ch04Entropy.integrableOn_of_continuousOn_closure hΩb ((hψs t₀).mul (hφs (t₀ + s)))
    have hint2 : IntegrableOn (fun x => φ (x, t₀) * ψ (x, t₀)) Ω :=
      Ch04Entropy.integrableOn_of_continuousOn_closure hΩb ((hφs t₀).mul (hψs t₀))
    have hnorm : (∫ x in Ω, φ (x, t₀) * ψ (x, t₀)) = 1 := h419.2.2.2.1 t₀
    have hkle : k ≤ C1 ^ 2 := by
      have : k ≤ ∫ x in Ω, C1 ^ 2 * (φ (x, t₀) * ψ (x, t₀)) := by
        refine setIntegral_mono_on hint1 (hint2.const_mul _) hΩo.measurableSet fun x hx => ?_
        obtain ⟨⟨h1, h2⟩, h3, -⟩ := hb x hx t₀
        obtain ⟨⟨-, h5⟩, -⟩ := hb x hx (t₀ + s)
        have h6 : φ (x, t₀ + s) ≤ C1 ^ 2 * φ (x, t₀) := by
          rw [div_le_iff₀ hC10] at h1
          nlinarith
        have hψ0 : 0 ≤ ψ (x, t₀) := le_trans (by positivity) h3
        nlinarith
      rwa [integral_const_mul, hnorm, mul_one] at this
    have hkge : 1 / C1 ^ 2 ≤ k := by
      have : ∫ x in Ω, 1 / C1 ^ 2 * (φ (x, t₀) * ψ (x, t₀)) ≤ k := by
        refine setIntegral_mono_on (hint2.const_mul _) hint1 hΩo.measurableSet fun x hx => ?_
        obtain ⟨⟨-, h2⟩, h3, -⟩ := hb x hx t₀
        obtain ⟨⟨h4, -⟩, -⟩ := hb x hx (t₀ + s)
        have h6 : 1 / C1 ^ 2 * φ (x, t₀) ≤ φ (x, t₀ + s) := by
          have : 1 / C1 ^ 2 * φ (x, t₀) ≤ 1 / C1 ^ 2 * C1 :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
          have e : 1 / C1 ^ 2 * C1 = 1 / C1 := by field_simp
          linarith
        have hψ0 : 0 ≤ ψ (x, t₀) := le_trans (by positivity) h3
        nlinarith
      rwa [integral_const_mul, hnorm, mul_one] at this
    have hk0 : 0 ≤ k := le_trans (by positivity) hkge
    -- the initial value lies in `X²(t₀)`
    have hz0 : (∫ x in Ω, ψ (x, t₀) * (fun x => φ (x, t₀ + s) - k * φ (x, t₀)) x) = 0 := by
      have e : (fun x => ψ (x, t₀) * (fun x => φ (x, t₀ + s) - k * φ (x, t₀)) x) =
          fun x => ψ (x, t₀) * φ (x, t₀ + s) - k * (φ (x, t₀) * ψ (x, t₀)) := by
        funext x; simp only; ring
      rw [e, integral_sub hint1 (hint2.const_mul k), integral_const_mul, hnorm, ← hk]
      ring
    have hz0c : ContinuousOn (fun x => φ (x, t₀ + s) - k * φ (x, t₀)) (closure Ω) :=
      (hφs (t₀ + s)).sub (continuousOn_const.mul (hφs t₀))
    have hzB : ∀ y ∈ closure Ω, |(fun x => φ (x, t₀ + s) - k * φ (x, t₀)) y| ≤ B := by
      refine abs_le_on_closure hz0c fun y hy => ?_
      obtain ⟨⟨h1, h2⟩, -⟩ := hb y hy t₀
      obtain ⟨⟨h3, h4⟩, -⟩ := hb y hy (t₀ + s)
      have hφ0 : 0 ≤ φ (y, t₀) := le_trans (by positivity) h1
      have hφ1 : 0 ≤ φ (y, t₀ + s) := le_trans (by positivity) h3
      have h5 : k * φ (y, t₀) ≤ C1 ^ 2 * C1 := mul_le_mul hkle h2 hφ0 (by positivity)
      have h6 : 0 ≤ k * φ (y, t₀) := mul_nonneg hk0 hφ0
      rw [abs_le]
      constructor <;> nlinarith
    have hE := hES t₀ t ht₀ _ hz0c hz0 _ hz B hzB
    set η : ℝ := C2 * Real.exp (-γ * (t - t₀)) * B with hη
    have hEx := hE x (subset_closure hx)
    have hEy := hE y (subset_closure hy)
    simp only at hEx hEy
    obtain ⟨⟨hx1, hx2⟩, -⟩ := hb x hx t
    obtain ⟨⟨hy1, hy2⟩, -⟩ := hb y hy t
    obtain ⟨⟨hxs1, hxs2⟩, -⟩ := hb x hx (t + s)
    -- lower bound for `g t`
    have hgt : 1 / (2 * C1 ^ 4) ≤ g t := by
      have h1 : 1 / C1 ^ 2 * (1 / C1) ≤ k * φ (x, t) := mul_le_mul hkge hx1 (by positivity) hk0
      have h2 : k * φ (x, t) - η ≤ g t * φ (x, t + s) := by
        have := (abs_le.1 hEx).1
        linarith
      have h3 : 1 / (2 * C1 ^ 3) ≤ g t * φ (x, t + s) := by
        have e : 1 / C1 ^ 2 * (1 / C1) = 1 / C1 ^ 3 := by field_simp
        have e2 : 1 / C1 ^ 3 - 1 / (2 * C1 ^ 3) = 1 / (2 * C1 ^ 3) := by field_simp; ring
        linarith
      have hgpos : 0 < g t := Real.exp_pos _
      have h4 : g t * φ (x, t + s) ≤ g t * C1 := mul_le_mul_of_nonneg_left hxs2 hgpos.le
      have h5 : 1 / (2 * C1 ^ 3) ≤ g t * C1 := h3.trans h4
      rw [div_le_iff₀ (by positivity)] at h5 ⊢
      nlinarith
    have hgpos : 0 < g t := Real.exp_pos _
    -- `g t · D = ε_x φ(y) − ε_y φ(x)`
    set εx : ℝ := g t * φ (x, t + s) - k * φ (x, t) with hεx
    set εy : ℝ := g t * φ (y, t + s) - k * φ (y, t) with hεy
    have hD : g t * (φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)) =
        εx * φ (y, t) - εy * φ (x, t) := by
      rw [hεx, hεy]; ring
    have hφy0 : 0 ≤ φ (y, t) := le_trans (by positivity) hy1
    have hφx0 : 0 ≤ φ (x, t) := le_trans (by positivity) hx1
    have hbound : |εx * φ (y, t) - εy * φ (x, t)| ≤ 2 * C1 * η := by
      have h1 : |εx * φ (y, t)| ≤ η * C1 := by
        rw [abs_mul, abs_of_nonneg hφy0]
        exact mul_le_mul hEx hy2 hφy0 (le_trans (abs_nonneg _) hEx)
      have h2 : |εy * φ (x, t)| ≤ η * C1 := by
        rw [abs_mul, abs_of_nonneg hφx0]
        exact mul_le_mul hEy hx2 hφx0 (le_trans (abs_nonneg _) hEy)
      calc |εx * φ (y, t) - εy * φ (x, t)| ≤ |εx * φ (y, t)| + |εy * φ (x, t)| :=
            abs_sub _ _
        _ ≤ η * C1 + η * C1 := add_le_add h1 h2
        _ = 2 * C1 * η := by ring
    have hDabs : g t * |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)| ≤ 2 * C1 * η := by
      calc g t * |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)|
          = |g t * (φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t))| := by
            rw [abs_mul, abs_of_pos hgpos]
        _ = |εx * φ (y, t) - εy * φ (x, t)| := by rw [hD]
        _ ≤ 2 * C1 * η := hbound
    have hη0 : 0 ≤ η := le_trans (abs_nonneg _) hEx
    have hfin : |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)| ≤ 4 * C1 ^ 5 * η := by
      set D := |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)|
      have hD0 : 0 ≤ D := abs_nonneg _
      have h1 : 1 / (2 * C1 ^ 4) * D ≤ 2 * C1 * η :=
        (mul_le_mul_of_nonneg_right hgt hD0).trans hDabs
      have e : D = 2 * C1 ^ 4 * (1 / (2 * C1 ^ 4) * D) := by field_simp
      rw [e]
      have : 2 * C1 ^ 4 * (1 / (2 * C1 ^ 4) * D) ≤ 2 * C1 ^ 4 * (2 * C1 * η) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      linarith
    calc |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)| ≤ 4 * C1 ^ 5 * η := hfin
      _ = K * Real.exp (-γ * (t - t₀)) := by rw [hη, hK]; ring
  -- letting `t₀ → −∞`
  have hlim : Tendsto (fun R => Real.exp (-(γ * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hγ)
  have hD0 : ∀ x ∈ Ω, ∀ y ∈ Ω, φ (x, t + s) * φ (y, t) = φ (y, t + s) * φ (x, t) := by
    intro x hx y hy
    have hsmall : ∀ᶠ R in atTop, C2 * Real.exp (-(γ * R)) * B ≤ 1 / (2 * C1 ^ 3) := by
      have h1 : Tendsto (fun R => C2 * Real.exp (-(γ * R)) * B) atTop (𝓝 0) := by
        simpa using (hlim.const_mul C2).mul_const B
      exact h1.eventually (ge_mem_nhds (by positivity))
    have hle : |φ (x, t + s) * φ (y, t) - φ (y, t + s) * φ (x, t)| ≤ 0 := by
      have h1 : Tendsto (fun R => K * Real.exp (-(γ * R))) atTop (𝓝 0) := by
        simpa using hlim.const_mul K
      refine ge_of_tendsto h1 ?_
      filter_upwards [hsmall, eventually_gt_atTop 0] with R hR hR0
      have e : -γ * (t - (t - R)) = -(γ * R) := by ring
      have := hstep (t - R) (by linarith) (by rw [e]; exact hR) x hx y hy
      rwa [e] at this
    have := abs_nonpos_iff.1 hle
    linarith
  -- normalisation
  obtain ⟨y₀, hy₀⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have hφy₀ : 0 < φ (y₀, t) := h418.2.2.2.2.1 _ ⟨subset_closure hy₀, mem_univ _⟩
  set lam : ℝ := φ (y₀, t + s) / φ (y₀, t) with hlam
  have hprop : ∀ x ∈ Ω, φ (x, t + s) = lam * φ (x, t) := fun x hx => by
    have := hD0 x hx y₀ hy₀
    rw [hlam]
    field_simp
    linarith
  have hint : (∫ x in Ω, φ (x, t + s)) = lam * ∫ x in Ω, φ (x, t) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hΩo.measurableSet fun x hx => hprop x hx
  rw [h418.2.2.2.2.2 (t + s), h418.2.2.2.2.2 t, mul_one] at hint
  have hon : ∀ x ∈ Ω, |φ (x, t + s) - φ (x, t)| ≤ 0 := fun x hx => by
    rw [hprop x hx, ← hint, one_mul, sub_self, abs_zero]
  intro x hx
  have h0 := abs_le_on_closure (f := fun x => φ (x, t + s) - φ (x, t))
    ((hφs (t + s)).sub (hφs t)) hon x hx
  have := abs_nonpos_iff.1 h0
  linarith

/-- **`H` is constant** for time-independent coefficients. -/
theorem H_eq_H_zero (hΩ : IsSmoothConnectedDomain Ω) (hβ : 0 < β ∧ β < 1)
    (hA : IsCoeffX β Ω a b c p0)
    (hat : ∀ x ∈ closure Ω, ∀ t : ℝ, a (x, t) = a (x, 0) ∧ b (x, t) = b (x, 0) ∧
      c (x, t) = c (x, 0)) (hp0t : ∀ x ∈ frontier Ω, ∀ t : ℝ, p0 (x, t) = p0 (x, 0))
    (h418 : IsDivNormalizedFloquetBundle Ω a b c p0 φ H)
    (h419 : IsDivAdjointBundle Ω a b c p0 φ H ψ) (hHb : ∃ M : ℝ, ∀ t, |H t| ≤ M) {C1 : ℝ}
    (hC1 : 1 < C1)
    (hbd : ∀ X ∈ Ω ×ˢ (univ : Set ℝ), (1 / C1 ≤ φ X ∧ φ X ≤ C1) ∧ (1 / C1 ≤ ψ X ∧ ψ X ≤ C1))
    (t : ℝ) : H t = H 0 := by
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hΩ).1.isOpen
  have hinv := phi_shift_eq hΩ hβ hA hat hp0t h418 h419 hHb hC1 hbd
  obtain ⟨x₀, hx₀⟩ := (isSmoothConnectedDomain_iff.mp hΩ).2.nonempty
  have heq := h418.2.2.1
  have hev : (fun Y : E × ℝ => φ (Y.1, Y.2 + t)) =ᶠ[𝓝 ((x₀, 0) : E × ℝ)] φ := by
    filter_upwards [(hΩo.prod isOpen_univ).mem_nhds (show ((x₀, 0) : E × ℝ) ∈ Ω ×ˢ univ from
      ⟨hx₀, mem_univ _⟩)] with Y hY
    exact hinv t Y.2 Y.1 (subset_closure hY.1)
  have h1 : divParabolicOp a b φ (x₀, t) = divParabolicOp a b φ (x₀, 0) := by
    have h2 := divParabolicOp_shift hΩo hat φ t (X := ((x₀, 0) : E × ℝ)) hx₀
    simp only [zero_add] at h2
    rw [← h2]
    exact divParabolicOp_congr a b hev
  have e1 := heq (x₀, t) ⟨hx₀, mem_univ _⟩
  have e0 := heq (x₀, 0) ⟨hx₀, mem_univ _⟩
  have hφt : φ (x₀, t) = φ (x₀, 0) := by
    have := hinv t 0 x₀ (subset_closure hx₀)
    rwa [zero_add] at this
  have hc : c (x₀, t) = c (x₀, 0) := (hat x₀ (subset_closure hx₀) t).2.2
  have hpos : 0 < φ (x₀, 0) := h418.2.2.2.2.1 _ ⟨subset_closure hx₀, mem_univ _⟩
  rw [h1, e0, hφt, hc] at e1
  have : (H 0 - H t) * φ (x₀, 0) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h
  · linarith
  · exact absurd h hpos.ne'

end

end ReactionDiffusionLib.LamLou.Internal.Ch04ExpSep

end
