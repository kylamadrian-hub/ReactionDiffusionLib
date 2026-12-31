/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.TauEig
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Adjoint
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.PotentialLip
import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem221Mass

/-!
# Comparison of periodic principal eigenvalues in the potential (internal)

For the periodic Neumann problem
`φ_t − d Δφ − c φ = λ φ` (`T = 1`), with `c₁ ≤ c₂` continuous and `1`-periodic:

* `dual_identity_pot`: for a forward solution `u` (potential `c₁`, eigenvalue `l₁`) and an
  adjoint solution `v` (potential `c₂`, eigenvalue `l₂`), `(l₁ − l₂) ∫∫ u v = ∫∫ (c₂ − c₁) u v`
  (Green identities of `Ch02Adj2.GreenDual`);
* `lt_of_potential`: `c₁ ≤ c₂` and `c₁ < c₂` somewhere in `Ω × (0, 1)` give
  `λ₁(c₂) < λ₁(c₁)` (the identity with `u = φ₁`, `v = ψ₂` the positive adjoint eigenfunction of
  `Ch02Adj2.exists_adjoint`);
* for `λ(τ, d, c)` of (2.38): `isTauEig_le_sub_of_potential` (`c₁ ≤ c₂ − κ` gives
  `λ(c₂) ≤ λ(c₁) − κ`, from `Ch02Reg.le_of_potential`), `isTauEig_antitone_potential`
  (`κ = 0`), `isTauEig_lt_of_potential` (strict).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Comp

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **The duality identity with two potentials.** If `u_t − d Δu − c₁ u = l₁ u` and
`−v_t − d Δv − c₂ v = l₂ v` a.e. on `Ω × (0, 1)` (both periodic, Neumann), then
`(l₁ − l₂) ∫∫ u v = ∫∫ (c₂ − c₁) u v`. -/
theorem dual_identity_pot {Ω : Set E} {O : Opens (E × ℝ)} (hΩ : IsSmoothConnectedDomain Ω)
    {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ} {uxx vxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut vt : E × ℝ → ℝ} (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1)) {d l₁ l₂ : ℝ}
    (hueq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d * uxx i i X - c₁ X * u X = l₁ * u X)
    (hveq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -vt X - ∑ i, d * vxx i i X - c₂ X * v X = l₂ * v X) :
    (l₁ - l₂) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X * v X =
      ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, (c₂ X - c₁ X) * (u X * v X) := by
  have hT := hu.integral_time_pair hv
  have hL := hu.integral_mul_lap_symm hΩ hv
  have I1 := hu.integrableOn_mul_lap hv.cont
  have I2 := hv.integrableOn_mul_lap hu.cont
  have I3 : IntegrableOn (fun X => u X * v X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hu.cont.mul hv.cont)
  have I4 : IntegrableOn (fun X => (c₂ X - c₁ X) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd ((hc₂.sub hc₁).mul (hu.cont.mul hv.cont))
  have hae : (fun X => v X * ut X + u X * vt X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)]
      fun X => ((d * (v X * ∑ i, uxx i i X) - d * (u X * ∑ i, vxx i i X)) +
        (l₁ - l₂) * (u X * v X)) - (c₂ X - c₁ X) * (u X * v X) := by
    filter_upwards [hueq, hveq] with X h1 h2
    rw [← Finset.mul_sum] at h1 h2
    linear_combination v X * h1 - u X * h2
  have J1 : IntegrableOn (fun X => d * (v X * ∑ i, uxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I1.const_mul d
  have J2 : IntegrableOn (fun X => d * (u X * ∑ i, vxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I2.const_mul d
  have J3 : IntegrableOn (fun X => (l₁ - l₂) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I3.const_mul _
  have K0 : IntegrableOn (fun X => d * (v X * ∑ i, uxx i i X) - d * (u X * ∑ i, vxx i i X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := J1.sub J2
  have K : IntegrableOn (fun X => d * (v X * ∑ i, uxx i i X) - d * (u X * ∑ i, vxx i i X) +
      (l₁ - l₂) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) := K0.add J3
  rw [integral_congr_ae hae, integral_sub K I4, integral_add K0 J3, integral_sub J1 J2,
    integral_const_mul, integral_const_mul, integral_const_mul, ← hL] at hT
  linarith

/-- `∫∫ f > 0` over `Ω × (0, 1)` for `f` continuous on `Ω̄ × [0, 1]`, nonnegative on
`Ω × (0, 1)` and positive at one point of `Ω × (0, 1)`. -/
theorem integral_pos_of_nonneg_of_pos {Ω : Set E} (hΩo : IsOpen Ω)
    (hΩb : Bornology.IsBounded Ω) {f : E × ℝ → ℝ} (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1))
    (hnn : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, 0 ≤ f X) {X₀ : E × ℝ} (hX₀ : X₀ ∈ Ω ×ˢ Ioo (0 : ℝ) 1)
    (hpos : 0 < f X₀) : 0 < ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X := by
  have hU : IsOpen (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.prod isOpen_Ioo
  have hsub : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hfU : ContinuousOn f (Ω ×ˢ Ioo (0 : ℝ) 1) := hf.mono hsub
  have hV : IsOpen (Ω ×ˢ Ioo (0 : ℝ) 1 ∩ f ⁻¹' Ioi 0) := hfU.isOpen_inter_preimage hU isOpen_Ioi
  have hm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hU.measurableSet
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' hm).2 (Eventually.of_forall fun X hX => hnn X hX))
    (integrableOn_cyl_of_continuousOn hΩb hf)]
  refine (hV.measure_pos volume ⟨X₀, hX₀, hpos⟩).trans_le (measure_mono fun X hX => ?_)
  exact ⟨(Function.mem_support).2 (ne_of_gt hX.2), hX.1⟩

/-- **Strict comparison in the potential** (`T = 1`, diffusion `d`): if `c₁ ≤ c₂` on
`Ω × (0, 1)` and `c₁ < c₂` at some point of `Ω × (0, 1)`, then `λ₁(c₂) < λ₁(c₁)`. -/
theorem lt_of_potential {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ univ))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {d : ℝ} (hd : 0 < d)
    {lam₁ lam₂ : ℝ}
    (h₁ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₁ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₁)
    (h₂ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₂ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₂)
    (hle : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₁ X ≤ c₂ X)
    (hlt : ∃ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₁ X < c₂ X) : lam₂ < lam₁ := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  have hc₂' : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1) :=
    hc₂.mono (prod_mono subset_rfl (subset_univ _))
  obtain ⟨φ, hφs, hφpos, -⟩ := id h₁
  obtain ⟨Dφ, φxx, φt, hφD, hφeq⟩ := perData_of_strong hΩo hΩb hφs
  obtain ⟨-, ψ, Dψ, ψxx, ψt, hψD, hψpos, hψeq⟩ := exists_adjoint hΩ hc₂ hper₂ hd h₂
  have hdual := dual_identity_pot hΩ hφD hψD hc₁ hc₂' hφeq hψeq
  obtain ⟨X₀, hX₀, hlt₀⟩ := hlt
  have hsub : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have hR := integral_pos_of_nonneg_of_pos hΩo hΩb
    (f := fun X => (c₂ X - c₁ X) * (φ X * ψ X)) ((hc₂'.sub hc₁).mul (hφD.cont.mul hψD.cont))
    (fun X hX => mul_nonneg (sub_nonneg.2 (hle X hX))
      (mul_pos (hφpos X (hsub hX)) (hψpos X (hsub hX))).le) hX₀
    (mul_pos (sub_pos.2 hlt₀) (mul_pos (hφpos X₀ (hsub hX₀)) (hψpos X₀ (hsub hX₀))))
  have hI := integral_pos_of_pos hΩ (f := fun X => φ X * ψ X) (hφD.cont.mul hψD.cont)
    fun X hX => mul_pos (hφpos X hX) (hψpos X hX)
  by_contra hcon
  have : (lam₁ - lam₂) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, φ X * ψ X ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hI.le
  linarith

/-- **Quantitative comparison for `λ(τ, d, c)`**: `c₁ ≤ c₂ − κ` on `Ω × (0, 1)` gives
`λ(τ, d, c₂) ≤ λ(τ, d, c₁) − κ`. -/
theorem isTauEig_le_sub_of_potential {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1))
    (hper₁ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₁ (x, t + 1) = c₁ (x, t))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) {l₁ l₂ κ : ℝ} (h₁ : IsTauEig Ω τ d c₁ l₁) (h₂ : IsTauEig Ω τ d c₂ l₂)
    (hle : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₁ X ≤ c₂ X - κ) : l₂ ≤ l₁ - κ := by
  have h := le_of_potential hΩ (hc₂.div_const τ) (hc₁.div_const τ)
    (fun x hx t => by simp only [hper₂ x hx t]) (fun x hx t => by simp only [hper₁ x hx t])
    (div_pos hd hτ) h₂ h₁ (M := -κ / τ) fun X hX => by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right (by linarith [hle X hX]) hτ.le
  rw [← sub_div] at h
  have := (div_le_div_iff_of_pos_right hτ).1 h
  linarith

/-- **Monotonicity for `λ(τ, d, c)`**: `c₁ ≤ c₂` on `Ω × (0, 1)` gives
`λ(τ, d, c₂) ≤ λ(τ, d, c₁)`. -/
theorem isTauEig_antitone_potential {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1))
    (hper₁ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₁ (x, t + 1) = c₁ (x, t))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) {l₁ l₂ : ℝ} (h₁ : IsTauEig Ω τ d c₁ l₁) (h₂ : IsTauEig Ω τ d c₂ l₂)
    (hle : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₁ X ≤ c₂ X) : l₂ ≤ l₁ := by
  have := isTauEig_le_sub_of_potential hΩ hc₁ hc₂ hper₁ hper₂ hτ hd h₁ h₂ (κ := 0)
    fun X hX => by rw [sub_zero]; exact hle X hX
  linarith

/-- **Strict comparison for `λ(τ, d, c)`**: `c₁ ≤ c₂` on `Ω × (0, 1)`, `c₁ < c₂` at some
point of `Ω × (0, 1)` give `λ(τ, d, c₂) < λ(τ, d, c₁)`. -/
theorem isTauEig_lt_of_potential {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ univ))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) {l₁ l₂ : ℝ} (h₁ : IsTauEig Ω τ d c₁ l₁) (h₂ : IsTauEig Ω τ d c₂ l₂)
    (hle : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₁ X ≤ c₂ X)
    (hlt : ∃ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₁ X < c₂ X) : l₂ < l₁ := by
  obtain ⟨X₀, hX₀, h₀⟩ := hlt
  have h := lt_of_potential hΩ (hc₁.div_const τ) (hc₂.div_const τ)
    (fun x hx t => by simp only [hper₂ x hx t]) (div_pos hd hτ) h₁ h₂
    (fun X hX => div_le_div_of_nonneg_right (hle X hX) hτ.le)
    ⟨X₀, hX₀, div_lt_div_of_pos_right h₀ hτ⟩
  exact (div_lt_div_iff_of_pos_right hτ).1 h

end ReactionDiffusionLib.LamLou.Internal.Ch02Comp

end
