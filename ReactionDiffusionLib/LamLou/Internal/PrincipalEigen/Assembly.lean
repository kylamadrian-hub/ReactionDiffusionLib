/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import Mathlib.Topology.EMetricSpace.Lipschitz
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliquePrincipalEigenvalue
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContCone
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Gap
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Correspondence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealPart

/-!
# Assembly of Lam–Lou, Theorem 1.3.6 from the resolvent

Lam–Lou, proof of Theorem 1.3.6 (pp. 16–18): the strong Krein–Rutman theorem (Theorem 1.3.4)
gives a principal eigenvalue `Λ₁` of `T`, and the definition of `T` then shows that (1.23) has
the principal eigenvalue `μ₁ = 1/Λ₁` with all required properties except assertion 2 (after
the shift by `k`); assertion 2 is proved on pp. 17–18.

For `N ≥ 1` the resolvent `T = (L + k)⁻¹ : C(Ω̄) → C(Ω̄)` (compact, strongly positive,
`setting_exists_resolvent`) and the identification of eigenvalues
(`isObliqueEigenvalue_iff_exists_isResolventEigen`) turn the abstract result
`exists_principal_of_resolvent_of_gap` into items 1–4, given the two PDE inputs of item 2:
* (`hd`, the book's (1.26)–(1.30)) an eigenvalue `μ` with `Re μ ≤ μ₁`, `μ₁` the eigenvalue of a
  positive eigenfunction, equals `μ₁`;
* (`hb`) eigenvalues in a vertical strip `α ≤ Re μ ≤ β` have bounded imaginary parts.

## Main statements

* `exists_principal_of_hd_hb`
* `exists_principal_of_hb`: the same with (1.26)–(1.30) discharged (`setting_eq_of_re_le`);
  only the bound `hb` on imaginary parts remains as a hypothesis.

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Theorem 1.3.4, Theorem 1.3.6 and its proof (pp. 16–18).
-/

public section

open Set
open scoped NNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **Lam–Lou, Theorem 1.3.6, for `N ≥ 1`, from the two inputs of item 2.** In the setting of
§1.1 with `p`, `p_0` Lipschitz on `∂Ω`, assume
* (`hd`, book (1.26)–(1.30)) if `φ₁ > 0` on `Ω̄` is an eigenfunction for `μ₁ ∈ ℝ`, every
  eigenvalue `μ` with `Re μ ≤ μ₁` equals `μ₁`;
* (`hb`) eigenvalues with `α ≤ Re μ ≤ β` have `|Im μ| ≤ M(α, β)`.
Then (1.23) has a principal eigenvalue. -/
theorem exists_principal_of_hd_hb (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    (hd : ∀ (μ₁ : ℝ) (φ₁ : EuclideanSpace ℝ (Fin N) → ℝ),
      IsObliqueStrongSolution Ω a b c p p0 φ₁ (fun x => μ₁ * φ₁ x) →
      (∀ x ∈ closure Ω, 0 < φ₁ x) → ∀ μ : ℂ, IsObliqueEigenvalue Ω a b c p p0 μ →
      μ.re ≤ μ₁ → μ = μ₁)
    (hb : ∀ α β : ℝ, ∃ M : ℝ, ∀ μ : ℂ, IsObliqueEigenvalue Ω a b c p p0 μ → α ≤ μ.re →
      μ.re ≤ β → |μ.im| ≤ M) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω a b c p p0 μ1 := by
  have hΩo := setting_isOpen hset
  have : CompactSpace (closure Ω) :=
    isCompact_iff_compactSpace.mp (setting_isCompact_closure hset)
  obtain ⟨x₀, hx₀⟩ := (setting_isConnected hset).nonempty
  have : Nontrivial C(closure Ω, ℝ) := ⟨⟨1, 0, fun h => one_ne_zero
    (congrArg (fun F : C(closure Ω, ℝ) => F ⟨x₀, subset_closure hx₀⟩) h)⟩⟩
  obtain ⟨k, hk, T, sol, hsol, hT, hcpt, hpos⟩ := setting_exists_resolvent hset hN hp hp0
  have hkΩ : ∀ x ∈ Ω, c x - k < 0 := fun x hx => by linarith [hk x (subset_closure hx)]
  have hiff := isObliqueEigenvalue_iff_exists_isResolventEigen hset hkΩ hsol hT
  -- a real resolvent eigenvector gives a strong eigenfunction
  have hreal : ∀ (μ : ℝ) (Φ : C(closure Ω, ℝ)), Φ = T ((μ + k) • Φ) →
      IsObliqueStrongSolution Ω a b c p p0 (sol ((μ + k) • Φ))
        (fun x => μ * sol ((μ + k) • Φ) x) ∧
      ∀ x : closure Ω, sol ((μ + k) • Φ) x = Φ x := by
    intro μ Φ hΦ
    have he : ∀ x : closure Ω, sol ((μ + k) • Φ) x = Φ x := fun x => by rw [← hT, ← hΦ]
    refine ⟨IsObliqueStrongSolution.congr_source hΩo (isObliqueStrongSolution_sol hset hsol _)
      fun x hx => ?_, he⟩
    have e1 : sol ((μ + k) • Φ) x = Φ ⟨x, subset_closure hx⟩ := he ⟨x, subset_closure hx⟩
    rw [extendClosure_of_mem _ (subset_closure hx), ContinuousMap.smul_apply, smul_eq_mul, e1]
    ring
  -- a strong solution of `L φ = g` gives `Φ = T (g + k φ)` in `C(Ω̄)`
  have hres : ∀ {φ g : EuclideanSpace ℝ (Fin N) → ℝ} (hφ : IsObliqueStrongSolution Ω a b c p p0 φ g)
      (F : C(closure Ω, ℝ)), (∀ x (hx : x ∈ Ω), F ⟨x, subset_closure hx⟩ = g x + k * φ x) →
      (⟨fun x => φ x, hφ.1.domRestrict⟩ : C(closure Ω, ℝ)) = T F := fun hφ F hF =>
    ContinuousMap.ext fun x => (apply_eq_of_isObliqueStrongSolution hset hkΩ hsol hT hφ F hF x).symm
  have hd' : ∀ (μ₁ : ℝ) (φ₁ : C(closure Ω, ℝ)), φ₁ ∈ interior (nonnegCone (closure Ω)) →
      φ₁ = T ((μ₁ + k) • φ₁) → ∀ (μ : ℂ) (u v : C(closure Ω, ℝ)), IsResolventEigen T k μ u v →
      μ.re ≤ μ₁ → μ = μ₁ := by
    intro μ₁ φ₁ hφ₁ hφ₁T μ u v hμ hre
    obtain ⟨hs, he⟩ := hreal μ₁ φ₁ hφ₁T
    refine hd μ₁ _ hs (fun x hx => ?_) μ ((hiff μ).2 ⟨u, v, hμ⟩) hre
    rw [he ⟨x, hx⟩]
    exact pos_of_mem_interior_nonnegCone hφ₁ _
  have hb' : ∀ α β : ℝ, ∃ M : ℝ, ∀ (μ : ℂ) (u v : C(closure Ω, ℝ)),
      IsResolventEigen T k μ u v → α ≤ μ.re → μ.re ≤ β → |μ.im| ≤ M := by
    intro α β
    obtain ⟨M, hM⟩ := hb α β
    exact ⟨M, fun μ u v hμ h1 h2 => hM μ ((hiff μ).2 ⟨u, v, hμ⟩) h1 h2⟩
  obtain ⟨μ₁, -, φ₁, hφ₁K, hφ₁T, hgeom, halg, ⟨δ, hδ, hgap⟩, huniq⟩ :=
    exists_principal_of_resolvent_of_gap isSolidCone_nonnegCone hcpt hpos k hd' hb'
  obtain ⟨hs, he⟩ := hreal μ₁ φ₁ hφ₁T
  set φ1 := sol ((μ₁ + k) • φ₁) with hφ1
  have he' : ∀ x (hx : x ∈ closure Ω), φ1 x = φ₁ ⟨x, hx⟩ := fun x hx => he ⟨x, hx⟩
  refine ⟨μ₁, φ1, hs, fun x hx => ?_, fun φ hφ => ?_, ?_, ⟨δ, hδ, fun μ hμ hne => ?_⟩,
    fun μ φ hφ hnn hne => ?_⟩
  · rw [he' x hx]
    exact pos_of_mem_interior_nonnegCone hφ₁K _
  · obtain ⟨s, hsΦ⟩ := hgeom _ (hres hφ ((μ₁ + k) • _) fun x hx => by
      change (μ₁ + k) * φ x = _; ring)
    refine ⟨s, fun x hx => ?_⟩
    have := congrArg (fun F : C(closure Ω, ℝ) => F ⟨x, hx⟩) hsΦ
    simp only [ContinuousMap.smul_apply, smul_eq_mul] at this
    change φ x = _ at this
    rw [this, he' x hx]
  · rintro ⟨ψ, hψ⟩
    refine halg ⟨_, hres hψ ((μ₁ + k) • _ + φ₁) fun x hx => ?_⟩
    change (μ₁ + k) * ψ x + φ₁ ⟨x, subset_closure hx⟩ = _
    rw [← he' x (subset_closure hx)]
    ring
  · obtain ⟨u, v, huv⟩ := (hiff μ).1 hμ
    exact hgap μ u v huv hne
  · refine huniq μ _ ⟨fun x => hnn x x.2, fun h0 => ?_⟩ (hres hφ ((μ + k) • _) fun x hx => by
      change (μ + k) * φ x = _; ring)
    obtain ⟨x, hx, hx0⟩ := hne
    exact hx0 (congrArg (fun F : C(closure Ω, ℝ) => F ⟨x, subset_closure hx⟩) h0)

/-- **Lam–Lou, Theorem 1.3.6, for `N ≥ 1`, from the bound on imaginary parts.** As
`exists_principal_of_hd_hb`, with (1.26)–(1.30) proved (`setting_eq_of_re_le`). -/
theorem exists_principal_of_hb (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω))
    (hb : ∀ α β : ℝ, ∃ M : ℝ, ∀ μ : ℂ, IsObliqueEigenvalue Ω a b c p p0 μ → α ≤ μ.re →
      μ.re ≤ β → |μ.im| ≤ M) :
    ∃ μ1 : ℝ, IsObliquePrincipalEigenvalue Ω a b c p p0 μ1 :=
  exists_principal_of_hd_hb hset hN hp hp0
    (fun _ _ hφ hpos _ hμ hre => setting_eq_of_re_le hset hφ hpos hμ hre) hb

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
