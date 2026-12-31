/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Reg.Lem228Core
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Rem222
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.Ch01Harnack.Data
import ReactionDiffusionLib.LamLou.Internal.Ch02Evol.WMPSource
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Items
import ReactionDiffusionLib.LamLou.Internal.SmallDiffusion.EigenBounds

/-!
# Lipschitz dependence of the periodic principal eigenvalue on the potential (internal)

For the periodic Neumann problem `φ_t − dΔφ − c φ = λ φ` (`T = 1`) with continuous periodic
potentials `c₁, c₂`: if `c₂ − c₁ ≤ M` in `Ω × (0, 1)` then `λ₁(c₁) − M ≤ λ₁(c₂)`
(`le_of_potential`); hence `|λ₁(c₁) − λ₁(c₂)| ≤ sup |c₁ − c₂|` (`abs_sub_le_of_potential`).

Proof (`N ≥ 1`): `V = e^{−(λ₁(c₁) − M) t} φ₁` (principal eigenfunction for `c₁`) solves the
`c₂`-equation with the source `(c₁ + M − c₂) V ≥ 0` and the Neumann condition; the weak maximum
principle with a source for `k⁻¹ e^{−λ₁(c₂) t} φ₂ − V` gives the bound, as in `le_of_super`.
`N = 0`: both eigenvalues are explicit (Remark 2.2.2).

Use: Corollary 2.2.11 assumes only continuous `c`; with this bound the limits of Lemmas
2.2.8 and 2.2.10 transfer from Hölder approximants.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Reg

open MeasureTheory Set Filter Topology TauCeti.PDE ReactionDiffusionLib.LamLou
open scoped ContDiff NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Change of the zero-order coefficient in a source solution. -/
theorem srcSol_change_coeff {Ω : Set E} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E}
    {c c' p0 F u : E × ℝ → ℝ} {s t : ℝ} (hu : Ch03Per.IsSrcSol Ω a b p c p0 s t F u) :
    Ch03Per.IsSrcSol Ω a b p c' p0 s t (fun X => F X + (c X - c' X) * u X) u := by
  refine ⟨hu.cont, fun Q' h1 h2 h3 => ?_, hu.grad⟩
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hu.strong Q' h1 h2 h3
  refine ⟨ut, ux, uxx, hW, heq.mono fun X hX => ?_⟩
  change _ = F X + (c X - c' X) * u X
  linear_combination hX

/-- **The comparison step with a source supersolution.** -/
theorem comp_step_src (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {d : ℝ}
    {cc : E × ℝ → ℝ} {lam0 Λ' : ℝ} (hlam0 : 0 < lam0) (hΛ' : 0 ≤ Λ')
    (hco : Ch01Huska.CoeffBdOn (Ω ×ˢ Ioo 0 1) lam0 Λ'
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 cc) {w V F : E × ℝ → ℝ}
    (hw : Ch03Per.IsSrcSol Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun X => -inwardUnitNormal Ω X.1) cc 0 0 1 (fun _ => 0) w)
    (hV : Ch03Per.IsSrcSol Ω (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0
      (fun X => -inwardUnitNormal Ω X.1) cc 0 0 1 F V)
    (hF : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, 0 ≤ F X)
    {κ : ℝ} (h0 : ∀ x ∈ closure Ω, κ * w (x, 0) ≤ V (x, 0)) :
    ∀ x ∈ closure Ω, κ * w (x, 1) ≤ V (x, 1) := by
  have hΩs := (isSmoothConnectedDomain_iff.mp hΩ).1
  have hΩo : IsOpen Ω := hΩ.isOpen
  have hSm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) 1) := hΩo.measurableSet.prod measurableSet_Ioo
  have hz := hw.comb κ hV
  obtain ⟨Dz, hDc, hDd, hBc⟩ := hz.grad
  have hfz : ∀ᵐ X ∂(volume.restrict (Ω ×ˢ Ioo (0 : ℝ) 1)), κ * 0 - F X ≤ 0 := by
    filter_upwards [ae_restrict_mem hSm] with X hX
    have := hF X hX
    linarith
  have hobl : ∀ X ∈ frontier Ω ×ˢ Ioc (0 : ℝ) 1,
      0 < inner ℝ ((fun X : E × ℝ => -inwardUnitNormal Ω X.1) X) (-inwardUnitNormal Ω X.1) ∧
        0 ≤ (0 : E × ℝ → ℝ) X := fun X hX =>
    ⟨SmallDiffusion.inner_normal_pos hΩ X.1 hX.1, le_rfl⟩
  have h0z : ∀ x ∈ closure Ω, κ * w (x, 0) - V (x, 0) ≤ 0 := fun x hx => by
    have := h0 x hx
    linarith
  have h := Ch02Evol.wmp_source (Ω := Ω) (τ := 0) (T := 1)
    (a := fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) (b := 0) (c := cc)
    (p := fun X => -inwardUnitNormal Ω X.1) (p0 := 0) (M := 0)
    (u := fun X => κ * w X - V X) (f := fun X => κ * 0 - F X) (Du := Dz) (k := Λ') (F := 0)
    hN hΩs hlam0 hco hΛ' (fun X hX => (le_abs_self _).trans (hco.hbd X hX).2.2) hz.cont
    (fun Q' h1 h2 h3 => Ch01Harnack.strongSol_sub (hz.strong Q' h1 h2 h3)) le_rfl hfz hDc hDd
    (fun X hX => (hBc X hX).le) hobl le_rfl h0z
  intro x hx
  have h1 := h x hx 1 ⟨zero_le_one, le_rfl⟩
  have e : Real.exp (Λ' * (1 - 0)) * (0 + 0 * (1 - 0)) = 0 := by ring
  rw [e] at h1
  exact sub_nonpos.1 h1

/-- **The potential bound** (`N ≥ 1`): `c₂ − c₁ ≤ M` gives `λ₁(c₁) − M ≤ λ₁(c₂)`. -/
theorem le_of_potential_pos (hN : 0 < N) {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {d : ℝ} (hd : 0 < d)
    {lam₁ lam₂ : ℝ}
    (h₁ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₁ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₁)
    (h₂ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₂ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₂)
    {M : ℝ} (hM : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₂ X - c₁ X ≤ M) :
    lam₁ - M ≤ lam₂ := by
  have hset₂ := Ch02Qual.neumann_setting hΩ hd hc₂
  have hK : IsCompact (closure Ω) := hΩ.isBounded.isCompact_closure
  have hne : (closure Ω).Nonempty := hΩ.nonempty.mono subset_closure
  obtain ⟨φ₁, hφ₁, hφ₁pos, -⟩ := h₁
  obtain ⟨φ₂, hφ₂, hφ₂pos, -⟩ := h₂
  have hφ₁c : ContinuousOn φ₁ (closure Ω ×ˢ Icc 0 1) := hφ₁.2.1.1
  have hφ₂c : ContinuousOn φ₂ (closure Ω ×ˢ Icc 0 1) := hφ₂.2.1.1
  have hper1 := Ch02Qual.eq_one_closure hφ₁c hφ₁.2.2.2
  have hper2 := Ch02Qual.eq_one_closure hφ₂c hφ₂.2.2.2
  have hw := Ch02Qual.srcSol_mul hφ₂ (m := fun _ => 0) contDiff_const
  have hv := srcSol_change_coeff (c' := fun X => c₂ X - (fun _ : ℝ => (0 : ℝ)) X.2)
    (Ch02Qual.srcSol_mul hφ₁ (m := fun _ => -M) contDiff_const)
  obtain ⟨lam0, Λ', hlam0, hΛ', hco⟩ := Ch02Qual.coeffBdOn_sub hset₂
    (fun x hx t => ⟨rfl, rfl, hper₂ x hx t⟩) (m := fun _ => 0) continuous_const
  have h0c : ∀ {f : E × ℝ → ℝ}, ContinuousOn f (closure Ω ×ˢ Icc 0 1) →
      ContinuousOn (fun x => f (x, 0)) (closure Ω) := fun hf =>
    hf.comp (continuous_id.prodMk continuous_const).continuousOn
      fun x hx => ⟨hx, le_rfl, zero_le_one⟩
  have hV0 : ∀ x ∈ closure Ω, 0 < φ₁ (x, 0) := fun x hx => hφ₁pos _ ⟨hx, le_rfl, zero_le_one⟩
  obtain ⟨x₀, hx₀, hmax⟩ := Ch02Eig.exists_ratio_max hK hne (h0c hφ₂c) (h0c hφ₁c) hV0
  obtain ⟨k, hk⟩ : ∃ k, k = φ₂ (x₀, 0) / φ₁ (x₀, 0) := ⟨_, rfl⟩
  have hkpos : 0 < k := hk ▸ div_pos (hφ₂pos _ ⟨hx₀, le_rfl, zero_le_one⟩) (hV0 x₀ hx₀)
  have hφ0 : φ₂ (x₀, 0) = k * φ₁ (x₀, 0) := by rw [hk, div_mul_cancel₀ _ (hV0 x₀ hx₀).ne']
  have hF : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, 0 ≤ (0 : ℝ) + ((c₁ X - (fun _ : ℝ => -M) X.2) -
      (c₂ X - (fun _ : ℝ => (0 : ℝ)) X.2)) *
      (Real.exp (-lam₁ * X.2 - ∫ s in (0 : ℝ)..X.2, (fun _ : ℝ => -M) s) * φ₁ X) := by
    intro X hX
    have h1 := hM X hX
    have h2 := hφ₁pos X ⟨subset_closure hX.1, Ioo_subset_Icc_self hX.2⟩
    refine add_nonneg le_rfl (mul_nonneg ?_ (mul_pos (Real.exp_pos _) h2).le)
    simp only
    linarith
  have h := comp_step_src hN hΩ hlam0 hΛ' hco hw hv hF (κ := k⁻¹) (fun x hx => by
      have h1 := hmax x hx
      rw [← hk] at h1
      simp only [mul_zero, intervalIntegral.integral_same, sub_zero, Real.exp_zero, one_mul]
      rw [inv_mul_le_iff₀ hkpos]
      exact h1) x₀ hx₀
  simp only [mul_one, intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul,
    intervalIntegral.integral_zero, ← hper1 x₀ hx₀, ← hper2 x₀ hx₀, hφ0] at h
  have e2 : k⁻¹ * (Real.exp (-lam₂) * (k * φ₁ (x₀, 0))) = Real.exp (-lam₂) * φ₁ (x₀, 0) := by
    field_simp
  rw [e2] at h
  have h2 := le_of_mul_le_mul_right h (hV0 x₀ hx₀)
  rw [Real.exp_le_exp] at h2
  linarith

/-- **The potential bound**: `c₂ − c₁ ≤ M` in `Ω × (0, 1)` gives `λ₁(c₁) − M ≤ λ₁(c₂)`. -/
theorem le_of_potential {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1))
    (hper₁ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₁ (x, t + 1) = c₁ (x, t))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {d : ℝ} (hd : 0 < d)
    {lam₁ lam₂ : ℝ}
    (h₁ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₁ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₁)
    (h₂ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₂ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₂)
    {M : ℝ} (hM : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, c₂ X - c₁ X ≤ M) :
    lam₁ - M ≤ lam₂ := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have e₁ := Ch02Qual.rem_2_2_2_dim_zero hN (Ch02Qual.neumann_setting hΩ hd hc₁)
      (fun x hx t => ⟨rfl, rfl, hper₁ x hx t⟩) h₁
    have e₂ := Ch02Qual.rem_2_2_2_dim_zero hN (Ch02Qual.neumann_setting hΩ hd hc₂)
      (fun x hx t => ⟨rfl, rfl, hper₂ x hx t⟩) h₂
    subst hN
    obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
    have hΩe : Ω = {x₀} := by
      ext x
      simp only [mem_singleton_iff]
      exact ⟨fun _ => Subsingleton.elim _ _, fun h => h ▸ hx₀⟩
    simp only [hΩe, image_singleton, csSup_singleton, csInf_singleton] at e₁ e₂
    have hmap : MapsTo (fun t : ℝ => (x₀, t)) (Icc 0 1) (closure {x₀} ×ˢ Icc (0 : ℝ) 1) :=
      fun t ht => ⟨subset_closure rfl, ht⟩
    rw [hΩe] at hc₁ hc₂ hM
    have hs₁ : ContinuousOn (fun t => c₁ (x₀, t)) (Icc 0 1) :=
      hc₁.comp (continuousOn_const.prodMk continuousOn_id) hmap
    have hs₂ : ContinuousOn (fun t => c₂ (x₀, t)) (Icc 0 1) :=
      hc₂.comp (continuousOn_const.prodMk continuousOn_id) hmap
    have key : ∀ t ∈ Icc (0 : ℝ) 1, c₂ (x₀, t) - c₁ (x₀, t) ≤ M := by
      have h := le_on_closure (s := Ioo (0 : ℝ) 1) (f := fun t => c₂ (x₀, t) - c₁ (x₀, t))
        (g := fun _ => M) (fun t ht => hM (x₀, t) ⟨rfl, ht⟩)
        (by rw [closure_Ioo zero_ne_one]; exact hs₂.sub hs₁)
        (by rw [closure_Ioo zero_ne_one]; exact continuousOn_const)
      rwa [closure_Ioo zero_ne_one] at h
    have hint : ∫ t in (0 : ℝ)..1, (c₂ (x₀, t) - c₁ (x₀, t)) ≤ ∫ _ in (0 : ℝ)..1, M :=
      intervalIntegral.integral_mono_on zero_le_one
        ((hs₂.sub hs₁).intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const key
    rw [intervalIntegral.integral_sub (hs₂.intervalIntegrable_of_Icc zero_le_one)
      (hs₁.intervalIntegrable_of_Icc zero_le_one)] at hint
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hint
    linarith [e₁.1, e₁.2, e₂.1, e₂.2]
  · exact le_of_potential_pos hN hΩ hc₂ hper₂ hd h₁ h₂ hM

/-- **Lipschitz dependence on the potential**: `|λ₁(c₁) − λ₁(c₂)| ≤ M` if `|c₁ − c₂| ≤ M` in
`Ω × (0, 1)`. -/
theorem abs_sub_le_of_potential {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω)
    {c₁ c₂ : E × ℝ → ℝ} (hc₁ : ContinuousOn c₁ (closure Ω ×ˢ Icc 0 1))
    (hc₂ : ContinuousOn c₂ (closure Ω ×ˢ Icc 0 1))
    (hper₁ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₁ (x, t + 1) = c₁ (x, t))
    (hper₂ : ∀ x ∈ closure Ω, ∀ t : ℝ, c₂ (x, t + 1) = c₂ (x, t)) {d : ℝ} (hd : 0 < d)
    {lam₁ lam₂ : ℝ}
    (h₁ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₁ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₁)
    (h₂ : IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c₂ (fun X => -inwardUnitNormal Ω X.1) 0
      lam₂)
    {M : ℝ} (hM : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 1, |c₁ X - c₂ X| ≤ M) :
    |lam₁ - lam₂| ≤ M := by
  have h1 := le_of_potential hΩ hc₁ hc₂ hper₁ hper₂ hd h₁ h₂ (M := M) fun X hX => by
    have := hM X hX; rw [abs_le] at this; linarith
  have h2 := le_of_potential hΩ hc₂ hc₁ hper₂ hper₁ hd h₂ h₁ (M := M) fun X hX => by
    have := hM X hX; rw [abs_le] at this; linarith
  rw [abs_le]
  constructor <;> linarith

end ReactionDiffusionLib.LamLou.Internal.Ch02Reg

end
