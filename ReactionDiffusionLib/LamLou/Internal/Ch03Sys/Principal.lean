/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Eigen
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.DimZero
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Spectral

/-!
# Principal eigenvalue of cooperative elliptic systems (Lam–Lou, Theorems 3.2.4, 3.2.5)

Lam–Lou, Theorem 3.2.4 (p. 63): if `c_{kℓ} ≥ 0` for `k ≠ ℓ`, then (3.11) has a principal
eigenvalue `λ_1`, meaning that `λ_1` has the smallest real part among all eigenvalues of
(3.11) and has an eigenfunction `(φ_k)` that can be chosen componentwise nonnegative.
Theorem 3.2.5 (p. 64): if `inf c_{kℓ} > 0` (`k ≠ ℓ`), `λ_1` is simple (item 1), has a positive
eigenfunction (item 3) and is the only eigenvalue with a nonnegative eigenfunction (item 4); the
strict, uniform gap of item 2 is not treated here.

Route: the resolvent route of Theorem 1.3.6 (not the book's semigroup route). The coupled
resolvent `T k = (𝓛 + k)⁻¹` (`SysResolvent`) is compact and positive with `r(T k) > 0`; the weak
Krein–Rutman theorem gives `λ_1 = r(T k)⁻¹ − k`, independent of `k`
(`exists_weak_principal_of_family`). Under irreducibility of the coupling (which follows from
`inf c_{kℓ} > 0`), `T k` is strongly positive and the strong Krein–Rutman theorem
(`exists_principal_of_resolvent`) gives items 1, 3, 4.

## Main statements

* `SysResolvent.exists_weak_principal`, `SysResolvent.exists_principal`
* `sys_exists_weak_principal` (Theorem 3.2.4)
* `sys_exists_principal_of_irreducible`, `sys_exists_principal` (Theorem 3.2.5, items 1, 3, 4,
  and `λ_1 ≤ Re μ`)

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorems 1.3.3, 1.3.4, 1.3.6, 3.2.4, 3.2.5, pp. 13–18, 63–64.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

namespace SysResolvent

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} [CompactSpace (closure Ω)]
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

omit [CompactSpace (closure Ω)] in
/-- A real strong eigenpair `(φ, 0)` for `μ ∈ ℝ` solves `L_j φ_j = ∑_l c_{jl} φ_l + μ φ_j`. -/
theorem isObliqueStrongSolution_of_pair_real (hΩ : IsOpen Ω) {μ : ℝ}
    {u v : Fin K → EuclideanSpace ℝ (Fin N) → ℝ} (h : IsSysEigenPair Ω a b C p p0 μ u v)
    (j : Fin K) : IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (u j)
      (fun x => ∑ l, C x j l * u l x + μ * u j x) :=
  IsObliqueStrongSolution.congr_source hΩ (h j).1 fun x _ => by
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- A real strong eigenfunction `φ` for `μ ∈ ℝ` gives `φ = T k ((μ + k) φ)` on `Ω̄`. -/
theorem restrictSys_eq_real (R : SysResolvent Ω a b C p p0) {k : ℝ} (hk : k ≥ R.k₀) {μ : ℝ}
    {φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
    (hφ : ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
      (fun x => ∑ l, C x j l * φ l x + μ * φ j x)) :
    restrictSys φ (fun j => (hφ j).1) =
      R.T k ((μ + k) • restrictSys φ (fun j => (hφ j).1)) := by
  funext j
  ext x
  rw [R.apply_eq k hk φ (fun j x => μ * φ j x) hφ _ (fun j y hy => ?_) j x]
  · rfl
  · simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, restrictSys_apply]
    ring

/-- **Theorem 3.2.4 for the resolvent family:** there is `λ₁` with `r(T k) = (λ₁ + k)⁻¹` for
all `k ≥ k₀`, a componentwise nonnegative nontrivial eigenfunction, and `λ₁ ≤ Re μ` for every
eigenvalue `μ` of (3.11). -/
theorem exists_weak_principal (R : SysResolvent Ω a b C p p0) (hΩ : IsOpen Ω) (hK : 0 < K) :
    ∃ lam1 : ℝ, (∀ k ≥ R.k₀, 0 < lam1 + k ∧ gelfandRadius (R.T k) = (lam1 + k)⁻¹) ∧
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∃ j, ∃ x ∈ Ω, φ j x ≠ 0) ∧ (∀ j, ∀ x ∈ closure Ω, 0 ≤ φ j x) ∧
        ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + lam1 * φ j x)) ∧
      ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re := by
  obtain ⟨lam1, hr, ⟨X₀, hXK, hX0, hXT⟩, hre⟩ := exists_weak_principal_of_family
    isTotalCone_sysCone (fun _ _ h1 h2 => norm_le_of_mem_sysCone h1 h2) R.compact R.pos
    (R.gelfandRadius_pos hK) fun k hk k' hk' μ u v h => R.transfer hΩ hk hk' h
  refine ⟨lam1, hr, ?_, fun μ hμ => ?_⟩
  · have hE := isResolventEigen_ofReal hX0 (hXT R.k₀ le_rfl)
    obtain ⟨u, v, hp, hu, -⟩ := R.exists_pair_of_isResolventEigen hΩ le_rfl hE
    refine ⟨u, exists_mem_ne_zero hX0 (fun j => (hp j).1.1) hu, fun j x hx => ?_,
      isObliqueStrongSolution_of_pair_real hΩ hp⟩
    rw [hu j ⟨x, hx⟩]
    exact hXK j _
  · obtain ⟨U, V, h⟩ := (R.isSysEigenvalue_iff hΩ le_rfl μ).1 hμ
    exact hre R.k₀ le_rfl μ U V h

/-- **Theorem 3.2.5, items 1, 3, 4, for the resolvent family** (strongly positive case): if the
coupling is irreducible, `λ₁ = r(T k₀)⁻¹ − k₀` has an eigenfunction `φ₁ > 0` on `Ω̄`, is
geometrically and algebraically simple, is the only real eigenvalue with a nonnegative
nontrivial eigenfunction, and `λ₁ ≤ Re μ` for every eigenvalue `μ`. -/
theorem exists_principal (R : SysResolvent Ω a b C p p0) (hΩ : IsOpen Ω) (hK : 0 < K)
    (hne : Ω.Nonempty)
    (hirr : ∀ J : Set (Fin K), J.Nonempty →
      (∀ j l, l ∈ J → j ≠ l → (∃ x ∈ Ω, 0 < C x j l) → j ∈ J) → J = univ) :
    ∃ lam1 : ℝ, ∃ φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ1 j)
        (fun x => ∑ l, C x j l * φ1 l x + lam1 * φ1 j x)) ∧
      (∀ j, ∀ x ∈ closure Ω, 0 < φ1 j x) ∧
      (∀ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + lam1 * φ j x)) →
          ∃ r : ℝ, ∀ j, ∀ x ∈ closure Ω, φ j x = r * φ1 j x) ∧
      (¬ ∃ ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (ψ j)
          (fun x => ∑ l, C x j l * ψ l x + lam1 * ψ j x + φ1 j x)) ∧
      (∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re) ∧
      ∀ (μ : ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + μ * φ j x)) →
        (∀ j, ∀ x ∈ closure Ω, 0 ≤ φ j x) → (∃ j, ∃ x ∈ Ω, φ j x ≠ 0) → μ = lam1 := by
  obtain ⟨x₀, hx₀⟩ := hne
  have : Nontrivial (Fin K → C(closure Ω, ℝ)) := ⟨⟨fun _ => 1, 0, fun h => one_ne_zero
    (congrArg (fun F : Fin K → C(closure Ω, ℝ) => F ⟨0, hK⟩ ⟨x₀, subset_closure hx₀⟩) h)⟩⟩
  set k := R.k₀ with hkdef
  obtain ⟨-, ⟨φ₁, hφ₁K, hφ₁T, hgeom, halg⟩, huniq, -⟩ := exists_principal_of_resolvent
    isSolidCone_sysCone (R.compact k le_rfl) (R.strongly_pos hirr k le_rfl) k
  set lam1 := (gelfandRadius (R.T k))⁻¹ - k with hlam1
  have hφ₁pos := mem_interior_sysCone.1 hφ₁K
  have hφ₁0 : φ₁ ≠ 0 := fun h => by
    have := hφ₁pos ⟨0, hK⟩ ⟨x₀, subset_closure hx₀⟩
    rw [h] at this
    exact lt_irrefl _ this
  obtain ⟨u, v, hp, hu, -⟩ :=
    R.exists_pair_of_isResolventEigen hΩ le_rfl (isResolventEigen_ofReal hφ₁0 hφ₁T)
  have hueq := isObliqueStrongSolution_of_pair_real hΩ hp
  refine ⟨lam1, u, hueq, fun j x hx => by rw [hu j ⟨x, hx⟩]; exact hφ₁pos j _,
    fun φ hφ => ?_, ?_, fun μ hμ => ?_, fun μ φ hφ hnn hne0 => ?_⟩
  · obtain ⟨s, hs⟩ := hgeom _ (R.restrictSys_eq_real le_rfl hφ)
    refine ⟨s, fun j x hx => ?_⟩
    have := congrArg (fun F : Fin K → C(closure Ω, ℝ) => F j ⟨x, hx⟩) hs
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, restrictSys_apply] at this
    rw [this, hu j ⟨x, hx⟩]
  · rintro ⟨ψ, hψ⟩
    have hψ' : ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (ψ j)
        (fun x => ∑ l, C x j l * ψ l x + (lam1 * ψ j x + u j x)) := fun j =>
      IsObliqueStrongSolution.congr_source hΩ (hψ j) fun x _ => by ring
    refine halg ⟨restrictSys ψ (fun j => (hψ j).1), ?_⟩
    funext j
    ext x
    rw [R.apply_eq k le_rfl ψ (fun j x => lam1 * ψ j x + u j x) hψ' _ (fun j y hy => ?_) j x]
    · rfl
    · simp only [Pi.add_apply, Pi.smul_apply, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        smul_eq_mul, restrictSys_apply, ← hu j ⟨y, subset_closure hy⟩]
      ring
  · obtain ⟨lam1', hr', -, hre⟩ := R.exists_weak_principal hΩ hK
    have h1 := (hr' k le_rfl).2
    have h2 : lam1' = lam1 := by
      rw [hlam1, h1, inv_inv]
      ring
    exact h2 ▸ hre μ hμ
  · obtain ⟨j, x, hx, hx0⟩ := hne0
    exact huniq μ _ ⟨fun j y => hnn j y y.2, restrictSys_ne_zero (fun j => (hφ j).1) hx hx0⟩
      (R.restrictSys_eq_real le_rfl hφ)

end SysResolvent

variable {N K : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : Fin K → EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : Fin K → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {p0 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ}
  {C : EuclideanSpace ℝ (Fin N) → Matrix (Fin K) (Fin K) ℝ}

/-- **Lam–Lou, Theorem 3.2.4** (cooperative elliptic system (3.11), weak form):
there is `λ₁ ∈ ℝ` with a componentwise nonnegative nontrivial eigenfunction and `λ₁ ≤ Re μ`
for every eigenvalue `μ`. Hypotheses as in `lamlou_thm_3_2_4`. -/
theorem sys_exists_weak_principal (hK : 1 ≤ K)
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) :
    ∃ lam1 : ℝ,
      (∃ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∃ j, ∃ x ∈ Ω, φ j x ≠ 0) ∧ (∀ j, ∀ x ∈ closure Ω, 0 ≤ φ j x) ∧
        ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + lam1 * φ j x)) ∧
      ∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re := by
  have hj₀ := hset ⟨0, hK⟩
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp (setting_isCompact_closure hj₀)
  obtain ⟨R⟩ := exists_sysResolvent_of_pos hK hset hp hp0 hC hcoop
  obtain ⟨lam1, -, h1, h2⟩ := R.exists_weak_principal (setting_isOpen hj₀) hK
  exact ⟨lam1, h1, h2⟩

/-- **Lam–Lou, Theorem 3.2.5, items 1, 3, 4, irreducible coupling**: as
`SysResolvent.exists_principal`, for a cooperative system whose coupling pattern
`{(j, l) : j ≠ l, c_{jl}(x) > 0 for some x ∈ Ω}` is irreducible. -/
theorem sys_exists_principal_of_irreducible (hK : 1 ≤ K)
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hcoop : ∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l)
    (hirr : ∀ J : Set (Fin K), J.Nonempty →
      (∀ j l, l ∈ J → j ≠ l → (∃ x ∈ Ω, 0 < C x j l) → j ∈ J) → J = univ) :
    ∃ lam1 : ℝ, ∃ φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ1 j)
        (fun x => ∑ l, C x j l * φ1 l x + lam1 * φ1 j x)) ∧
      (∀ j, ∀ x ∈ closure Ω, 0 < φ1 j x) ∧
      (∀ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + lam1 * φ j x)) →
          ∃ r : ℝ, ∀ j, ∀ x ∈ closure Ω, φ j x = r * φ1 j x) ∧
      (¬ ∃ ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (ψ j)
          (fun x => ∑ l, C x j l * ψ l x + lam1 * ψ j x + φ1 j x)) ∧
      (∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re) ∧
      ∀ (μ : ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + μ * φ j x)) →
        (∀ j, ∀ x ∈ closure Ω, 0 ≤ φ j x) → (∃ j, ∃ x ∈ Ω, φ j x ≠ 0) → μ = lam1 := by
  have hj₀ := hset ⟨0, hK⟩
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp (setting_isCompact_closure hj₀)
  obtain ⟨R⟩ := exists_sysResolvent_of_pos hK hset hp hp0 hC hcoop
  exact R.exists_principal (setting_isOpen hj₀) hK (setting_isConnected hj₀).nonempty hirr

/-- Positive off-diagonal infima (Theorem 3.2.5's hypothesis) make the coupling cooperative and
irreducible. -/
theorem irreducible_of_inf_pos (hne : Ω.Nonempty)
    (hcoop : ∀ j l, j ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x j l) :
    (∀ j l, j ≠ l → ∀ x ∈ Ω, 0 ≤ C x j l) ∧
    ∀ J : Set (Fin K), J.Nonempty →
      (∀ j l, l ∈ J → j ≠ l → (∃ x ∈ Ω, 0 < C x j l) → j ∈ J) → J = univ := by
  refine ⟨fun j l hjl x hx => ?_, fun J ⟨l, hl⟩ hcl => eq_univ_of_forall fun j => ?_⟩
  · obtain ⟨ε, hε, h⟩ := hcoop j l hjl
    exact hε.le.trans (h x hx)
  · by_cases hjl : j = l
    · exact hjl ▸ hl
    · obtain ⟨ε, hε, h⟩ := hcoop j l hjl
      obtain ⟨x, hx⟩ := hne
      exact hcl j l hl hjl ⟨x, hx, hε.trans_le (h x hx)⟩

/-- **Lam–Lou, Theorem 3.2.5, items 1, 3, 4** (hypotheses as in `lamlou_thm_3_2_5`):
`inf_Ω c_{kℓ} > 0` for `k ≠ ℓ`. Also `λ₁ ≤ Re μ` for every
eigenvalue (the strict uniform gap of item 2 is not part of this statement). -/
theorem sys_exists_principal (hK : 1 ≤ K)
    (hset : ∀ j, IsObliqueEllipticSetting Ω (a j) (b j) (fun _ => 0) (p j) (p0 j))
    (hC : ContinuousOn C (closure Ω))
    (hp : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p j) (frontier Ω))
    (hp0 : ∀ j, ∃ L : NNReal, LipschitzOnWith L (p0 j) (frontier Ω))
    (hcoop : ∀ j l, j ≠ l → ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Ω, ε ≤ C x j l) :
    ∃ lam1 : ℝ, ∃ φ1 : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
      (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ1 j)
        (fun x => ∑ l, C x j l * φ1 l x + lam1 * φ1 j x)) ∧
      (∀ j, ∀ x ∈ closure Ω, 0 < φ1 j x) ∧
      (∀ φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + lam1 * φ j x)) →
          ∃ r : ℝ, ∀ j, ∀ x ∈ closure Ω, φ j x = r * φ1 j x) ∧
      (¬ ∃ ψ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ,
        ∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (ψ j)
          (fun x => ∑ l, C x j l * ψ l x + lam1 * ψ j x + φ1 j x)) ∧
      (∀ μ : ℂ, IsSysEigenvalue Ω a b C p p0 μ → lam1 ≤ μ.re) ∧
      ∀ (μ : ℝ) (φ : Fin K → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ j, IsObliqueStrongSolution Ω (a j) (b j) (fun _ => 0) (p j) (p0 j) (φ j)
          (fun x => ∑ l, C x j l * φ l x + μ * φ j x)) →
        (∀ j, ∀ x ∈ closure Ω, 0 ≤ φ j x) → (∃ j, ∃ x ∈ Ω, φ j x ≠ 0) → μ = lam1 := by
  obtain ⟨hco, hirr⟩ :=
    irreducible_of_inf_pos (setting_isConnected (hset ⟨0, hK⟩)).nonempty hcoop
  exact sys_exists_principal_of_irreducible hK hset hC hp hp0 hco hirr

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
