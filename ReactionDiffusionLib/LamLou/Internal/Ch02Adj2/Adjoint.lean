/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.GreenDual
public import ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.Reflect
public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Ch02.Thm2_1_1
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# The adjoint periodic problem (internal)

Lam–Lou, §2.2 (proof of Theorem 2.2.13: "let `v_τ` be the principal eigenfunction of the adjoint
problem"). For the periodic Neumann problem `φ_t − d Δφ − c φ = λ φ` with continuous periodic `c`
and principal eigenvalue `λ₁`, the adjoint problem `−ψ_t − d Δψ − c ψ = λ ψ` (Neumann, periodic)
has a positive solution `ψ` with the same `λ = λ₁` (`exists_adjoint`).

* `ψ(x, t) = w(x, 1 − t)` with `w` the principal eigenfunction of the forward problem with the
  potential `c(x, 1 − t)` (Theorem 2.1.1), eigenvalue `λ̃` (time reflection, `Reflect`).
* `λ̃ = λ₁` by the duality identity (`dual_identity`)
  `(λ₁ − λ₂) ∫∫ u v = (d₂ − d₁) ∫∫ v Δu` for a forward solution `u` (diffusion `d₁`, eigenvalue
  `λ₁`) and an adjoint solution `v` (diffusion `d₂`, eigenvalue `λ₂`), from the Green identities
  of `GreenDual`, and `∫∫ φ ψ > 0`.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.dual_identity`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_principal_trefl`
* `ReactionDiffusionLib.LamLou.Internal.Ch02Adj2.exists_adjoint`
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE TopologicalSpace
  ReactionDiffusionLib.LamLou.Internal.Ch02Reg
open scoped ENNReal NNReal ContDiff

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

attribute [local instance] volume_isAddHaarMeasure_prod

/-- **The duality identity.** If `u_t − d₁ Δu − c u = λ₁ u` and `−v_t − d₂ Δv − c v = λ₂ v` a.e.
on `Ω × (0, 1)` (both periodic, Neumann), then `(λ₁ − λ₂) ∫∫ u v = (d₂ − d₁) ∫∫ v Δu`. -/
theorem dual_identity {Ω : Set E} {O : Opens (E × ℝ)} (hΩ : IsSmoothConnectedDomain Ω)
    {u v : E × ℝ → ℝ} {Du Dv : E × ℝ → E →L[ℝ] ℝ} {uxx vxx : Fin N → Fin N → E × ℝ → ℝ}
    {ut vt : E × ℝ → ℝ} (hu : PerData Ω O u Du uxx ut) (hv : PerData Ω O v Dv vxx vt)
    {c : E × ℝ → ℝ} {d₁ d₂ l₁ l₂ : ℝ}
    (hueq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      ut X - ∑ i, d₁ * uxx i i X - c X * u X = l₁ * u X)
    (hveq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -vt X - ∑ i, d₂ * vxx i i X - c X * v X = l₂ * v X) :
    (l₁ - l₂) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, u X * v X =
      (d₂ - d₁) * ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, v X * ∑ i, uxx i i X := by
  have hT := hu.integral_time_pair hv
  have hL := hu.integral_mul_lap_symm hΩ hv
  have I1 := hu.integrableOn_mul_lap hv.cont
  have I2 := hv.integrableOn_mul_lap hu.cont
  have I3 : IntegrableOn (fun X => u X * v X) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    integrableOn_cyl_of_continuousOn hu.bdd (hu.cont.mul hv.cont)
  have hae : (fun X => v X * ut X + u X * vt X) =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 1)]
      fun X => (d₁ * (v X * ∑ i, uxx i i X) - d₂ * (u X * ∑ i, vxx i i X)) +
        (l₁ - l₂) * (u X * v X) := by
    filter_upwards [hueq, hveq] with X h1 h2
    rw [← Finset.mul_sum] at h1 h2
    linear_combination v X * h1 - u X * h2
  have J1 : IntegrableOn (fun X => d₁ * (v X * ∑ i, uxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I1.const_mul d₁
  have J2 : IntegrableOn (fun X => d₂ * (u X * ∑ i, vxx i i X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I2.const_mul d₂
  have J12 : IntegrableOn (fun X => d₁ * (v X * ∑ i, uxx i i X) - d₂ * (u X * ∑ i, vxx i i X))
      (Ω ×ˢ Ioo (0 : ℝ) 1) := J1.sub J2
  have J3 : IntegrableOn (fun X => (l₁ - l₂) * (u X * v X)) (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    I3.const_mul _
  rw [integral_congr_ae hae, integral_add J12 J3, integral_sub J1 J2, integral_const_mul,
    integral_const_mul, integral_const_mul, ← hL] at hT
  linarith

/-- `∫∫ f > 0` for `f` continuous and positive on `Ω̄ × [0, 1]`, `Ω` a smooth connected domain. -/
theorem integral_pos_of_pos {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {f : E × ℝ → ℝ}
    (hf : ContinuousOn f (closure Ω ×ˢ Icc 0 1))
    (hpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < f X) :
    0 < ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X := by
  have hΩc := hΩ
  rw [isSmoothConnectedDomain_def] at hΩc
  obtain ⟨x₁, hx₁⟩ := hΩc.2.nonempty
  have hK : IsCompact (closure Ω ×ˢ Icc (0 : ℝ) 1) := hΩ.isBounded.isCompact_closure.prod
    isCompact_Icc
  obtain ⟨X₀, hX₀, hmin⟩ := hK.exists_isMinOn ⟨(x₁, 0), subset_closure hx₁, le_rfl, zero_le_one⟩
    hf
  have hm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩ.isOpen.measurableSet.prod measurableSet_Ioo
  have hvol : 0 < volume (Ω ×ˢ Ioo (0 : ℝ) 1) :=
    (hΩ.isOpen.prod isOpen_Ioo).measure_pos volume ⟨(x₁, 1 / 2), hx₁, by norm_num, by norm_num⟩
  have hfin : volume (Ω ×ˢ Ioo (0 : ℝ) 1) ≠ ⊤ :=
    (hΩ.isBounded.prod (Metric.isBounded_Ioo 0 1)).measure_lt_top.ne
  have hsub : Ω ×ˢ Ioo (0 : ℝ) 1 ⊆ closure Ω ×ˢ Icc 0 1 :=
    prod_mono subset_closure Ioo_subset_Icc_self
  have h1 : ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X₀ ≤ ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X :=
    setIntegral_mono_on (integrableOn_const hfin) (integrableOn_cyl_of_continuousOn hΩ.isBounded hf)
      hm fun X hX => hmin (hsub hX)
  have h2 : 0 < ∫ X in Ω ×ˢ Ioo (0 : ℝ) 1, f X₀ := by
    rw [setIntegral_const, smul_eq_mul]
    exact mul_pos (ENNReal.toReal_pos hvol.ne' hfin) (hpos X₀ hX₀)
  linarith

/-- **Theorem 2.1.1 for the time-reflected potential** `c(x, 1 − t)` (continuous periodic `c`). -/
theorem exists_principal_trefl {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) :
    ∃ lam : ℝ, IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (trefl X))
      (fun X => -inwardUnitNormal Ω X.1) 0 lam := by
  have hcr : ContinuousOn (fun X => c (trefl X)) (closure Ω ×ˢ Icc 0 1) :=
    hc.comp continuous_trefl.continuousOn fun X hX => ⟨hX.1, mem_univ _⟩
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  refine lamlou_thm_2_1_1 (Ch02Qual.neumann_setting hΩ hd hcr)
    (fun x hx t => ⟨rfl, rfl, ?_⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    ⟨1, Ln, by norm_num, le_rfl, fun x hx y hy t s => ⟨?_, ?_⟩⟩
  · have h := hcper x hx (-t)
    change c (x, 1 - (t + 1)) = c (x, 1 - t)
    rw [show (1 : ℝ) - (t + 1) = -t by ring, show (1 : ℝ) - t = -t + 1 by ring, h]
  · have h1 := hLn.dist_le_mul x hx y hy
    have h2 : 0 ≤ |t - s| ^ (1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    rw [dist_eq_norm] at h1
    calc _ ≤ (Ln : ℝ) * dist x y := h1
      _ ≤ (Ln : ℝ) * (dist x y + |t - s| ^ (1 : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) Ln.2
  · have h2 : 0 ≤ |t - s| ^ (1 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
    change |(0 : ℝ) - 0| ≤ _
    rw [sub_self, abs_zero]
    exact mul_nonneg Ln.2 (add_nonneg dist_nonneg h2)

/-- **The adjoint principal eigenfunction**. For a smooth connected domain, `c`
continuous on `Ω̄ × ℝ` and `1`-periodic, `d > 0` and the principal eigenvalue `λ₁` of
`φ_t − d Δφ − c φ = λ φ` (Neumann, periodic), there is `ψ > 0` on `Ω̄ × [0, 1]` with `PerData`
(periodic, Neumann) and `−ψ_t − d Δψ − c ψ = λ₁ ψ` a.e. on `Ω × (0, 1)`. Moreover `ψ` is the
time reflection of a principal eigenfunction of the problem with the potential `c(x, 1 − t)`,
whose principal eigenvalue is also `λ₁`. -/
theorem exists_adjoint {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ univ))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d)
    {lam : ℝ} (hlam : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam) :
    IsPeriodicParabolicPrincipalEigenvalue Ω 1 (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun X => c (trefl X)) (fun X => -inwardUnitNormal Ω X.1) 0 lam ∧
    ∃ (ψ : E × ℝ → ℝ) (Dψ : E × ℝ → E →L[ℝ] ℝ) (ψxx : Fin N → Fin N → E × ℝ → ℝ)
      (ψt : E × ℝ → ℝ), PerData Ω (cyl Ω hΩ.isOpen) ψ Dψ ψxx ψt ∧
      (∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < ψ X) ∧
      ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
        -ψt X - ∑ i, d * ψxx i i X - c X * ψ X = lam * ψ X := by
  have hΩo := hΩ.isOpen
  have hΩb := hΩ.isBounded
  obtain ⟨lr, hlr⟩ := exists_principal_trefl hΩ hc hcper hd
  obtain ⟨w, hws, hwpos, -⟩ := id hlr
  obtain ⟨Dw, wxx, wt, hwD, hweq⟩ := perData_of_strong hΩo hΩb hws
  obtain ⟨φ, hφs, hφpos, -⟩ := id hlam
  obtain ⟨Dφ, φxx, φt, hφD, hφeq⟩ := perData_of_strong hΩo hΩb hφs
  have hψD := hwD.reflect
  have hψeq : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo 0 1)),
      -(-wt (trefl X)) - ∑ i, d * wxx i i (trefl X) - c X * w (trefl X) =
        lr * w (trefl X) := by
    filter_upwards [ae_trefl hΩo.measurableSet hweq] with X hX
    have e : c (trefl (trefl X)) = c X := by simp [trefl]
    rw [e] at hX
    linear_combination hX
  have hψpos : ∀ X ∈ closure Ω ×ˢ Icc (0 : ℝ) 1, 0 < w (trefl X) := fun X hX =>
    hwpos _ (mapsTo_trefl_Icc _ hX)
  have hdual := dual_identity hΩ hφD hψD hφeq hψeq
  rw [sub_self, zero_mul] at hdual
  have hpos := integral_pos_of_pos hΩ (hφD.cont.mul hψD.cont)
    fun X hX => mul_pos (hφpos X hX) (hψpos X hX)
  have hl : lr = lam := by
    have := mul_eq_zero.1 hdual
    rcases this with h | h
    · linarith
    · exact absurd h hpos.ne'
  subst hl
  exact ⟨hlr, _, _, _, _, hψD, hψpos, hψeq.mono fun X hX => by linear_combination hX⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Adj2

end
