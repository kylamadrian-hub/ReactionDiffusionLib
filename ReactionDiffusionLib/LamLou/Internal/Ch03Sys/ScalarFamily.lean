/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ResolventOp
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Resolvent
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Correspondence
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.MaxPrinciple
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.ObliqueProblem.Internal.Remark631.Fredholm
import ReactionDiffusionLib.LamLou.Internal.Ch03Sys.Cone

/-!
# The scalar resolvents `(L + s)⁻¹` on `C(Ω̄)` for all large shifts `s`

Lam–Lou, proof of Theorem 1.3.6 (p. 16) constructs `T = (L + k)⁻¹` on `C(Ω̄)` for one large `k`
(`setting_exists_resolvent`). The coupled resolvent of a cooperative system (§3.2) is a
Neumann series that needs the scalar resolvents for every large shift `s`, with `‖(L + s)⁻¹‖ → 0`
as `s → ∞`. Both are derived here from the single-shift construction:
* solvability of `(L + s) v = f` for `s ≥ k`: `v = T g` with `g + (s − k) T g = f`; the map
  `1 + (s − k) T` is one-to-one by uniqueness of strong solutions, hence onto by the Fredholm
  alternative (`T` is compact);
* decay: with `e = T_k 1 ≥ δ > 0`, the identity `e = T_s (1 + (s − k) e)` and positivity give
  `(1 + (s − k) δ) T_s 1 ≤ e`, and `‖T_s‖ ≤ ‖T_s 1‖`.

## Main statements

* `exists_holder_solution_of_shift`
* `setting_exists_resolvent_family`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, p. 16; §3.2.
-/

public section

open Set

namespace ReactionDiffusionLib.LamLou.Internal.Ch03Sys

open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- Strong solutions only depend on the values of the zero-order coefficient. -/
theorem isObliqueStrongSolution_congr_coeff {c' : EuclideanSpace ℝ (Fin N) → ℝ}
    (hcc : ∀ x, c x = c' x) {u f : EuclideanSpace ℝ (Fin N) → ℝ}
    (h : IsObliqueStrongSolution Ω a b c p p0 u f) : IsObliqueStrongSolution Ω a b c' p p0 u f := by
  obtain rfl : c = c' := funext hcc
  exact h

/-- **Solvability for every larger shift.** If `(L + k₀) v = f`, `B v = 0` has a Hölder
continuous strong solution for every `f ∈ C(Ω̄)` (exponent `m`), and `c − k₀ ≤ −1`, then so has
`(L + s) v = f` for every `s ≥ k₀`. -/
theorem exists_holder_solution_of_shift (hset : IsObliqueEllipticSetting Ω a b c p p0)
    [CompactSpace (closure Ω)] {k₀ m : ℝ} (hk₀ : ∀ x ∈ closure Ω, c x - k₀ ≤ -1) (hm : 0 < m)
    (hex : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
      ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω a b (fun x => c x - k₀) p p0 v f ∧
        ∃ M : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * dist x y ^ m)
    {s : ℝ} (hs : k₀ ≤ s) :
    ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
      ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω a b (fun x => c x - s) p p0 v f ∧
        ∃ M : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * dist x y ^ m := by
  have hΩo := setting_isOpen hset
  have hset0 := setting_sub_const hset k₀
  have hsets := setting_sub_const hset s
  have hc0 : ∀ x ∈ Ω, c x - k₀ < 0 := fun x hx => by linarith [hk₀ x (subset_closure hx)]
  have hcs : ∀ x ∈ Ω, c x - s < 0 := fun x hx => by linarith [hk₀ x (subset_closure hx)]
  obtain ⟨T₀, sol₀, hsol₀, hT₀, hcpt₀, -⟩ := exists_resolvent_of_solutions hset0 hc0 hm hex
  -- a solution of `(L + k₀) w = F − (s − k₀) w` solves `(L + s) w = F`
  have hshift : ∀ {w F : EuclideanSpace ℝ (Fin N) → ℝ},
      IsObliqueStrongSolution Ω a b (fun x => c x - k₀) p p0 w (fun x => F x - (s - k₀) * w x) →
      IsObliqueStrongSolution Ω a b (fun x => c x - s) p p0 w F := by
    intro w F h
    have h1 := (isObliqueStrongSolution_sub_const_iff (c := fun x => c x - k₀) (s - k₀)).1 h
    exact isObliqueStrongSolution_congr_coeff (fun x => by ring)
      (IsObliqueStrongSolution.congr_source hΩo h1 fun x _ => by ring)
  have happ : ∀ g : C(closure Ω, ℝ), ∀ x : closure Ω,
      ((1 + (s - k₀) • T₀) g) x = g x + (s - k₀) * T₀ g x := fun g x => rfl
  have hinj : Function.Injective
      ((1 : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ)) + (s - k₀) • T₀) := by
    refine (injective_iff_map_eq_zero _).2 fun g hg => ?_
    have hg' : ∀ x : closure Ω, g x = -((s - k₀) * sol₀ g x) := fun x => by
      have := congrArg (fun G : C(closure Ω, ℝ) => G x) hg
      simp only [happ, ContinuousMap.zero_apply] at this
      rw [← hT₀]
      linarith
    have hw := hshift (IsObliqueStrongSolution.congr_source hΩo (hsol₀ g)
      (f' := fun x => 0 - (s - k₀) * sol₀ g x) fun x hx => by
        rw [extendClosure_of_mem _ (subset_closure hx), hg' ⟨x, subset_closure hx⟩]
        ring)
    have hz := IsObliqueStrongSolution.congr_source hΩo (IsObliqueStrongSolution.const_mul hw 0)
      (f' := fun _ => 0) fun x _ => by ring
    have h0 := eqOn_closure_of_isObliqueStrongSolution hsets hcs hw hz
    ext x
    rw [hg' x, ContinuousMap.zero_apply, h0 x.2]
    ring
  have hsurj := ObliqueProblem.Remark631.surjective_add_of_injective
    (A := (1 : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))) ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩⟩
    (hcpt₀.smul (s - k₀)) hinj
  intro f hf
  obtain ⟨g, hgF⟩ := hsurj ⟨fun x => f x, hf.domRestrict⟩
  obtain ⟨v, hv, M, hM⟩ := hex (extendClosure Ω g) (continuousOn_extendClosure g)
  have hvT := eqOn_closure_of_isObliqueStrongSolution hset0 hc0 hv (hsol₀ g)
  refine ⟨v, hshift (IsObliqueStrongSolution.congr_source hΩo hv fun x hx => ?_), M, hM⟩
  have h1 := congrArg (fun G : C(closure Ω, ℝ) => G ⟨x, subset_closure hx⟩) hgF
  simp only [happ] at h1
  rw [extendClosure_of_mem _ (subset_closure hx), hvT (subset_closure hx),
    ← hT₀ g ⟨x, subset_closure hx⟩]
  change _ = f x at h1
  linarith

/-- **The scalar resolvents `(L + s)⁻¹`, `s ≥ s₀`** (from Lam–Lou, proof of Theorem 1.3.6,
p. 16). In the setting of §1.1 with `N ≥ 1` and `p`, `p_0` Lipschitz on `∂Ω`, there is `s₀` with
`c − s₀ ≤ −1` on `Ω̄` and, for each `s ≥ s₀`, a compact strongly positive operator `T s` on
`C(Ω̄)`, `T s f` the strong solution of `L v + s v = f`, `B v = 0`; moreover `‖T s‖ → 0` as
`s → ∞`. -/
theorem setting_exists_resolvent_family (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp : ∃ K : NNReal, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : NNReal, LipschitzOnWith K p0 (frontier Ω)) [CompactSpace (closure Ω)] :
    ∃ s₀ : ℝ, (∀ x ∈ closure Ω, c x - s₀ ≤ -1) ∧
      ∃ (T : ℝ → C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
        (sol : ℝ → C(closure Ω, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ),
        (∀ s ≥ s₀, ∀ f, IsObliqueStrongSolution Ω a b (fun x => c x - s) p p0 (sol s f)
          (extendClosure Ω f)) ∧
        (∀ s ≥ s₀, ∀ f (x : closure Ω), T s f x = sol s f x) ∧
        (∀ s ≥ s₀, IsCompactOperator (T s)) ∧
        (∀ s ≥ s₀, T s '' (nonnegCone (closure Ω) \ {0}) ⊆ interior (nonnegCone (closure Ω))) ∧
        ∀ ε > 0, ∃ s₁ ≥ s₀, ∀ s ≥ s₁, ‖T s‖ ≤ ε := by
  obtain ⟨k₀, hk₀, q0, -, -, m, hm, hex⟩ := setting_exists_shift_solution hset hN hp hp0
  have hex' : ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
      ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
        IsObliqueStrongSolution Ω a b (fun x => c x - k₀) p p0 v f ∧
        ∃ M : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * dist x y ^ m :=
    fun f hf => (hex f hf).imp fun _ h => ⟨h.1, h.2.1⟩
  have hfam : ∀ s, k₀ ≤ s → ∃ (T : C(closure Ω, ℝ) →L[ℝ] C(closure Ω, ℝ))
      (sol : C(closure Ω, ℝ) → EuclideanSpace ℝ (Fin N) → ℝ),
      (∀ f, IsObliqueStrongSolution Ω a b (fun x => c x - s) p p0 (sol f) (extendClosure Ω f)) ∧
      (∀ f (x : closure Ω), T f x = sol f x) ∧ IsCompactOperator T ∧
      T '' (nonnegCone (closure Ω) \ {0}) ⊆ interior (nonnegCone (closure Ω)) :=
    fun s hs => exists_resolvent_of_solutions (setting_sub_const hset s)
      (fun x hx => by linarith [hk₀ x (subset_closure hx)]) hm
      (exists_holder_solution_of_shift hset hk₀ hm hex' hs)
  choose! T sol hsol hT hcpt hspos using hfam
  refine ⟨k₀, hk₀, T, sol, hsol, hT, hcpt, hspos, ?_⟩
  have hposT : ∀ s ≥ k₀, ∀ f : C(closure Ω, ℝ), (∀ x, 0 ≤ f x) → ∀ x, 0 ≤ T s f x := by
    intro s hs f hf x
    by_cases h0 : f = 0
    · simp [h0]
    · exact (pos_of_mem_interior_nonnegCone (hspos s hs ⟨f, ⟨hf, h0⟩, rfl⟩) x).le
  intro ε hε
  rcases isEmpty_or_nonempty (closure Ω) with hE | hE
  · refine ⟨k₀, le_rfl, fun s _ => (T s).opNorm_le_bound hε.le fun f => ?_⟩
    have : T s f = 0 := ContinuousMap.ext fun x => isEmptyElim x
    rw [this, norm_zero]
    positivity
  set e := T k₀ 1 with he
  have hepos : ∀ x, 0 < e x := pos_of_mem_interior_nonnegCone
    (hspos k₀ le_rfl ⟨1, ⟨fun _ => zero_le_one, fun h => by
      obtain ⟨x⟩ := hE
      exact one_ne_zero (congrArg (fun G : C(closure Ω, ℝ) => G x) h)⟩, rfl⟩)
  obtain ⟨x₀, -, hmin⟩ := isCompact_univ.exists_isMinOn univ_nonempty e.continuous.continuousOn
  set δ := e x₀ with hδ
  have hδpos : 0 < δ := hepos x₀
  have hδle : ∀ x, δ ≤ e x := fun x => hmin (mem_univ x)
  -- `T s (1 + (s − k₀) e) = e`
  have hid : ∀ s ≥ k₀, T s (1 + (s - k₀) • e) = e := by
    intro s hs
    have hφ := isObliqueStrongSolution_sol hset (hsol k₀ le_rfl) 1
    ext x
    rw [apply_eq_of_isObliqueStrongSolution hset (fun y hy => by
      linarith [hk₀ y (subset_closure hy)]) (hsol s hs) (hT s hs) hφ _ (fun y hy => ?_) x,
      he, hT k₀ le_rfl]
    rw [extendClosure_of_mem _ (subset_closure hy)]
    simp only [ContinuousMap.add_apply, ContinuousMap.one_apply, ContinuousMap.smul_apply,
      smul_eq_mul, he, hT k₀ le_rfl]
    ring
  have hbound : ∀ s ≥ k₀, ‖T s‖ ≤ ‖e‖ / (1 + (s - k₀) * δ) := by
    intro s hs
    have hden : 0 < 1 + (s - k₀) * δ := by nlinarith
    refine (norm_le_norm_apply_one (hposT s hs)).trans ?_
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun x => ?_
    have h1 := congrArg (fun G : C(closure Ω, ℝ) => G x) (hid s hs)
    simp only [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
      smul_eq_mul] at h1
    have h2 := hposT s hs (e - δ • 1) (fun y => by
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      linarith [hδle y]) x
    rw [map_sub, map_smul] at h2
    simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply, smul_eq_mul] at h2
    have h3 := hposT s hs 1 (fun _ => zero_le_one) x
    have h4 : e x ≤ ‖e‖ := (le_abs_self _).trans ((Real.norm_eq_abs _) ▸ e.norm_coe_le_norm x)
    have hsk : 0 ≤ s - k₀ := by linarith
    rw [Real.norm_eq_abs, abs_of_nonneg h3, le_div_iff₀ hden]
    nlinarith [mul_nonneg hsk h2]
  refine ⟨k₀ + ‖e‖ / (ε * δ), le_add_of_nonneg_right (by positivity), fun s hs => ?_⟩
  have hs' : k₀ ≤ s := le_trans (le_add_of_nonneg_right (by positivity)) hs
  refine (hbound s hs').trans ?_
  have hden : 0 < 1 + (s - k₀) * δ := by nlinarith
  rw [div_le_iff₀ hden]
  have h1 : ‖e‖ / (ε * δ) ≤ s - k₀ := by linarith
  rw [div_le_iff₀ (by positivity)] at h1
  nlinarith

end ReactionDiffusionLib.LamLou.Internal.Ch03Sys

end
