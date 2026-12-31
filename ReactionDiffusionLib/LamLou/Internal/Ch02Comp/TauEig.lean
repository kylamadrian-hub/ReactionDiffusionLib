/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Comp.Shift
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomain
public import PaperLib.Analysis.ParabolicEllipticSchauder.DefiningBoundary
import ReactionDiffusionLib.LamLou.Internal.Ch02Freq.EigenScale
import ReactionDiffusionLib.LamLou.Ch02.Thm2_1_1
import ReactionDiffusionLib.LamLou.Internal.Ch02Qual.Lem221Parts
import ReactionDiffusionLib.LamLou.Internal.DiffusionDependence.BoundaryLipschitz

/-!
# The principal eigenvalue `λ(τ, d, c)` of (2.38) (internal)

Lam–Lou, proof of Theorem 2.3.2
(p. 53): "let `λ(τ, d, c)` denote the principal eigenvalue of the linear problem
`τ ∂_t φ − d Δφ = c φ + λ φ` in `Ω × [0, 1]`, `n · ∇φ = 0`, `φ(x, 0) = φ(x, 1)`" (2.38).
Dividing by `τ`, this is the periodic problem (2.1) with `T = 1`, `a = (d/τ) I`, `b = 0`,
potential `c/τ`, Neumann condition and eigenvalue `λ/τ` (`IsTauEig`). For `τ = 1` it is (2.4),
`λ(d, c) = λ(1, d, c)` (`isTauEig_one_iff`).

* `isTauEig_add_const`: `λ(τ, d, c + k) = λ(τ, d, c) − k`;
* `isTauEig_of_freq`, `freq_of_isTauEig`, `isTauEig_eq_freq`: `λ(τ, d, c) = d Λ(τ/d)` with
  `Λ` the frequency function of Theorem 2.2.13 for the potential `c/d` (principal eigenvalue of
  `∂_t u − Δu − (c/d)(x, τ' t) u = Λ(τ') u`, period `1/τ'`);
* `exists_isTauEig`, `exists_freq_family`: existence (Theorem 2.1.1);
* `isTauEig_eq_zero`, `isTauEig_zero_of_pos`: a nonnegative nontrivial periodic strong solution
  of `τ φ_t − d Δφ = c φ` gives `λ(τ, d, c) = 0` (item 4).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Comp

open MeasureTheory Set TauCeti.PDE

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- `lam = λ(τ, d, c)`, the principal eigenvalue of (2.38) `τ φ_t − d Δφ = c φ + λ φ`
(period `1`, Neumann), written as (2.1) divided by `τ`. -/
@[expose] def IsTauEig (Ω : Set E) (τ d : ℝ) (c : E × ℝ → ℝ) (lam : ℝ) : Prop :=
  IsPeriodicParabolicPrincipalEigenvalue Ω 1 (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ))
    0 (fun X => c X / τ) (fun X => -inwardUnitNormal Ω X.1) 0 (lam / τ)

/-- `λ(1, d, c)` is the principal eigenvalue `λ(d, c)` of (2.4). -/
theorem isTauEig_one_iff {Ω : Set E} {d : ℝ} {c : E × ℝ → ℝ} {lam : ℝ} :
    IsTauEig Ω 1 d c lam ↔ IsPeriodicParabolicPrincipalEigenvalue Ω 1
      (fun _ => d • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 c (fun X => -inwardUnitNormal Ω X.1) 0
      lam := by
  simp only [IsTauEig, div_one]

/-- **Shift of the potential**: `λ(τ, d, c + k) = λ(τ, d, c) − k`. -/
theorem isTauEig_add_const {Ω : Set E} {τ d k lam : ℝ} {c c' : E × ℝ → ℝ}
    (hc : ∀ X, c' X = c X + k) (h : IsTauEig Ω τ d c lam) : IsTauEig Ω τ d c' (lam - k) := by
  have h' := principal_add_const (k := k / τ) (c' := fun X => c' X / τ)
    (fun X => by simp only [hc, add_div]) h
  unfold IsTauEig
  rwa [sub_div]

/-- **From the frequency form**: if `Λ` is the principal eigenvalue of
`∂_t u − Δu − (c/d)(x, (τ/d) t) u = Λ u` with period `1/(τ/d)`, then `λ(τ, d, c) = d Λ`. -/
theorem isTauEig_of_freq {Ω : Set E} (hΩ : IsOpen Ω) {τ d : ℝ} (hτ : 0 < τ) (hd : 0 < d)
    {c : E × ℝ → ℝ} {Λ : ℝ}
    (h : IsPeriodicParabolicPrincipalEigenvalue Ω (1 / (τ / d))
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ / d * X.2) / d)
      (fun X => -inwardUnitNormal Ω X.1) 0 Λ) :
    IsTauEig Ω τ d c (d * Λ) := by
  have hκ : 0 < d / τ := div_pos hd hτ
  have hT : d / τ * 1 = 1 / (τ / d) := by field_simp
  have h' := Ch02Freq.principal_tscale (a' := fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ))
    (b' := 0) (c' := fun X => c X / τ) (p' := fun X => -inwardUnitNormal Ω X.1) (p0' := 0)
    hΩ hκ hT (fun _ => rfl) (fun _ => by simp) (fun X => ?_) (fun _ => rfl) (fun _ => rfl) h
  · unfold IsTauEig
    rwa [show d * Λ / τ = d / τ * Λ by ring]
  · change c X / τ = d / τ * (c (X.1, τ / d * (d / τ * X.2)) / d)
    rw [show τ / d * (d / τ * X.2) = X.2 by field_simp]
    field_simp

/-- **To the frequency form**: `λ(τ, d, c) / d` is the principal eigenvalue of
`∂_t u − Δu − (c/d)(x, (τ/d) t) u = Λ u` with period `1/(τ/d)`. -/
theorem freq_of_isTauEig {Ω : Set E} (hΩ : IsOpen Ω) {τ d : ℝ} (hτ : 0 < τ) (hd : 0 < d)
    {c : E × ℝ → ℝ} {lam : ℝ} (h : IsTauEig Ω τ d c lam) :
    IsPeriodicParabolicPrincipalEigenvalue Ω (1 / (τ / d))
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ / d * X.2) / d)
      (fun X => -inwardUnitNormal Ω X.1) 0 (lam / d) := by
  have hκ : 0 < τ / d := div_pos hτ hd
  have hT : τ / d * (1 / (τ / d)) = 1 := by field_simp
  have h' := Ch02Freq.principal_tscale (a' := fun _ => (1 : Matrix (Fin N) (Fin N) ℝ))
    (b' := 0) (c' := fun X => c (X.1, τ / d * X.2) / d)
    (p' := fun X => -inwardUnitNormal Ω X.1) (p0' := 0)
    hΩ hκ hT (fun _ => ?_) (fun _ => by simp) (fun X => ?_) (fun _ => rfl) (fun _ => rfl) h
  · rwa [show τ / d * (lam / τ) = lam / d by field_simp] at h'
  · rw [smul_smul, show τ / d * (d / τ) = 1 by field_simp, one_smul]
  · field_simp

/-- **Frequency form**: `λ(τ, d, c) = d Λ(τ/d)` for any frequency function `Λ` of
Theorem 2.2.13 for the potential `c/d`. -/
theorem isTauEig_eq_freq {Ω : Set E} (hΩo : IsOpen Ω) (hne : Ω.Nonempty) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) {c : E × ℝ → ℝ} {Λ : ℝ → ℝ}
    (hΛ : ∀ τ' : ℝ, 0 < τ' → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ')
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ' * X.2) / d)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Λ τ'))
    {lam : ℝ} (h : IsTauEig Ω τ d c lam) : lam = d * Λ (τ / d) := by
  have hκ : 0 < τ / d := div_pos hτ hd
  have e := principal_unique hne (one_div_pos.2 hκ) (freq_of_isTauEig hΩo hτ hd h) (hΛ _ hκ)
  rw [← e]
  field_simp

/-- Existence of `λ(τ, d, c)` for `c` continuous on `Ω̄ × [0, 1]`, `1`-periodic
(Theorem 2.1.1). -/
theorem exists_isTauEig {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d) : ∃ lam : ℝ, IsTauEig Ω τ d c lam := by
  have hcτ : ContinuousOn (fun X => c X / τ) (closure Ω ×ˢ Icc 0 1) := hc.div_const τ
  obtain ⟨Ln, hLn⟩ := DiffusionDependence.exists_lipschitzOnWith_neg_inwardUnitNormal hΩ
  have h2 : ∀ t s : ℝ, 0 ≤ |t - s| ^ (1 : ℝ) := fun t s => Real.rpow_nonneg (abs_nonneg _) _
  have hp : ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖-inwardUnitNormal Ω x - -inwardUnitNormal Ω y‖ ≤ (Ln : ℝ) * (dist x y + |t - s| ^ (1 : ℝ))
        ∧ |(0 : ℝ) - 0| ≤ (Ln : ℝ) * (dist x y + |t - s| ^ (1 : ℝ)) := by
    intro x hx y hy t s
    have h1 := hLn.dist_le_mul x hx y hy
    have h3 := h2 t s
    rw [dist_eq_norm] at h1
    refine ⟨h1.trans (mul_le_mul_of_nonneg_left (by linarith) Ln.2), ?_⟩
    rw [sub_self, abs_zero]
    exact mul_nonneg Ln.2 (add_nonneg dist_nonneg h3)
  obtain ⟨l₀, hl₀⟩ := lamlou_thm_2_1_1 (Ch02Qual.neumann_setting hΩ (div_pos hd hτ) hcτ)
    (fun x hx t => ⟨rfl, rfl, by simp only [hcper x hx t]⟩) (fun _ _ _ => ⟨rfl, rfl⟩)
    ⟨1, Ln, by norm_num, le_rfl, hp⟩
  refine ⟨τ * l₀, ?_⟩
  unfold IsTauEig
  rwa [mul_div_cancel_left₀ _ hτ.ne']

/-- A frequency function `Λ` (as in Theorem 2.2.13) for the potential `c/d` exists. -/
theorem exists_freq_family {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {d : ℝ} (hd : 0 < d) :
    ∃ Λ : ℝ → ℝ, ∀ τ' : ℝ, 0 < τ' → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ')
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ' * X.2) / d)
      (fun X => -inwardUnitNormal Ω X.1) 0 (Λ τ') := by
  have H : ∀ τ' : ℝ, ∃ l : ℝ, 0 < τ' → IsPeriodicParabolicPrincipalEigenvalue Ω (1 / τ')
      (fun _ => (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c (X.1, τ' * X.2) / d)
      (fun X => -inwardUnitNormal Ω X.1) 0 l := by
    intro τ'
    rcases lt_or_ge 0 τ' with hτ' | hτ'
    · obtain ⟨lam, hlam⟩ := exists_isTauEig hΩ hc hcper (mul_pos hτ' hd) hd
      have h := freq_of_isTauEig hΩ.isOpen (mul_pos hτ' hd) hd hlam
      simp only [mul_div_cancel_right₀ _ hd.ne'] at h
      exact ⟨_, fun _ => h⟩
    · exact ⟨0, fun h => absurd h (not_lt.2 hτ')⟩
  choose Λ hΛ using H
  exact ⟨Λ, hΛ⟩

/-- **Zero eigenvalue**: a nonnegative nontrivial periodic strong solution of `τ φ_t − d Δφ = c φ`
(Neumann) forces `λ(τ, d, c) = 0` (item 4). -/
theorem isTauEig_eq_zero {Ω : Set E} {τ d : ℝ} (hτ : 0 < τ) {c φ : E × ℝ → ℝ} {lam : ℝ}
    (h : IsTauEig Ω τ d c lam)
    (hφ : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / τ)
      (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun _ => 0))
    (hnn : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 ≤ φ X) (hX : ∃ X ∈ Ω ×ˢ Ioc 0 1, φ X ≠ 0) :
    lam = 0 := by
  obtain ⟨-, -, -, -, -, -, h4⟩ := h
  have e : (fun X : E × ℝ => (0 : ℝ) * φ X) = fun _ => 0 := funext fun X => zero_mul _
  have h1 := h4 0 φ (by rw [e]; exact hφ) hnn hX
  rcases div_eq_zero_iff.1 h1.symm with h2 | h2
  · exact h2
  · exact absurd h2 hτ.ne'

/-- **Zero eigenvalue, with existence**: if `τ φ_t − d Δφ = c φ` (Neumann, periodic) has a
nonnegative nontrivial strong solution, then `λ(τ, d, c) = 0`. -/
theorem isTauEig_zero_of_pos {Ω : Set E} (hΩ : IsSmoothConnectedDomain Ω) {c φ : E × ℝ → ℝ}
    (hc : ContinuousOn c (closure Ω ×ˢ Icc 0 1))
    (hcper : ∀ x ∈ closure Ω, ∀ t : ℝ, c (x, t + 1) = c (x, t)) {τ d : ℝ} (hτ : 0 < τ)
    (hd : 0 < d)
    (hφ : IsPeriodicParabolicStrongSolution Ω 1
      (fun _ => (d / τ) • (1 : Matrix (Fin N) (Fin N) ℝ)) 0 (fun X => c X / τ)
      (fun X => -inwardUnitNormal Ω X.1) 0 φ (fun _ => 0))
    (hnn : ∀ X ∈ closure Ω ×ˢ Icc 0 1, 0 ≤ φ X) (hX : ∃ X ∈ Ω ×ˢ Ioc 0 1, φ X ≠ 0) :
    IsTauEig Ω τ d c 0 := by
  obtain ⟨lam, hlam⟩ := exists_isTauEig hΩ hc hcper hτ hd
  have e := isTauEig_eq_zero hτ hlam hφ hnn hX
  rwa [e] at hlam

end ReactionDiffusionLib.LamLou.Internal.Ch02Comp

end
