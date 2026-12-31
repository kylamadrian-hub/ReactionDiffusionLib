/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch02.IsPeriodicParabolicPrincipalEigenvalue

/-!
# The periodic principal eigenvalue under a constant shift of the potential (internal)

For the periodic problem (2.1)
`φ_t − aⁱʲ D_{ij} φ − bⁱ D_i φ − c φ = λ φ` (any coefficients, any period `T`):

* `isPeriodicStrong_add_const`: `u_t + L u = f` with potential `c` is `u_t + L' u = f − k u`
  with potential `c + k`;
* `principal_add_const`: if `λ₁` is the principal eigenvalue for `c`, then `λ₁ − k` is the
  principal eigenvalue for `c + k` (every item of `IsPeriodicParabolicPrincipalEigenvalue`
  moves; complex eigenvalues are shifted by `−k`);
* `principal_unique`: the principal eigenvalue is unique (item 4 applied to the positive
  eigenfunction of the other one).
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Comp

open MeasureTheory Set

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

/-- Moving a constant `k` from the right side into the potential. -/
theorem isPeriodicStrong_add_const {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c c' p0 u f f' : E × ℝ → ℝ} {k : ℝ}
    (h : IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f) (hc : ∀ X, c' X = c X + k)
    (hf : ∀ X, f' X = f X - k * u X) :
    IsPeriodicParabolicStrongSolution Ω T a b c' p p0 u f' := by
  obtain ⟨hs, hsub, hsup, hper⟩ := h
  refine ⟨fun q hq => ?_, hsub, hsup, hper⟩
  obtain ⟨ut, ux, uxx, hW, heq⟩ := hs q hq
  refine ⟨ut, ux, uxx, hW, heq.mono fun X hX => ?_⟩
  rw [hc, hf]
  linear_combination hX

/-- **Shift of the potential**: `λ₁(c + k) = λ₁(c) − k`. -/
theorem principal_add_const {Ω : Set E} {T : ℝ} {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b p : E × ℝ → E} {c c' p0 : E × ℝ → ℝ} {k lam : ℝ} (hc : ∀ X, c' X = c X + k)
    (h : IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 lam) :
    IsPeriodicParabolicPrincipalEigenvalue Ω T a b c' p p0 (lam - k) := by
  have hc' : ∀ X, c X = c' X + -k := fun X => by rw [hc]; ring
  have back : ∀ u f f' : E × ℝ → ℝ, IsPeriodicParabolicStrongSolution Ω T a b c' p p0 u f →
      (∀ X, f' X = f X + k * u X) → IsPeriodicParabolicStrongSolution Ω T a b c p p0 u f' :=
    fun u f f' hu hf => isPeriodicStrong_add_const hu hc' fun X => by rw [hf]; ring
  obtain ⟨φ1, hφ1, hpos, hgeo, halg, ⟨δ, hδ, hgap⟩, h4⟩ := h
  refine ⟨φ1, isPeriodicStrong_add_const hφ1 hc fun X => by ring, hpos,
    fun φ hφ => hgeo φ (back _ _ _ hφ fun X => by ring),
    fun ⟨ψ, hψ⟩ => halg ⟨ψ, back _ _ _ hψ fun X => by ring⟩, ⟨δ, hδ, fun μ hμ hne => ?_⟩,
    fun μ φ hφ hnn hX => ?_⟩
  · obtain ⟨u, v, hX, hu, hv⟩ := hμ
    set ν : ℂ := ⟨μ.re + k, μ.im⟩ with hν
    have hν' : IsPeriodicParabolicEigenvalue Ω T a b c p p0 ν :=
      ⟨u, v, hX, back _ _ _ hu fun X => by simp only [hν]; ring,
        back _ _ _ hv fun X => by simp only [hν]; ring⟩
    have hne' : ∀ n : ℤ, ν ≠ ⟨lam, 2 * Real.pi * n / T⟩ := by
      intro n hn
      apply hne n
      have hre : μ.re + k = lam := congrArg Complex.re hn
      have him : μ.im = 2 * Real.pi * n / T := congrArg Complex.im hn
      apply Complex.ext
      · simp only
        linarith
      · simp only
        exact him
    have h1 := hgap ν hν' hne'
    simp only [hν] at h1
    linarith
  · have h1 := h4 (μ + k) φ (back _ _ _ hφ fun X => by ring) hnn hX
    linarith

/-- **Uniqueness of the principal eigenvalue** (`Ω ≠ ∅`, `T > 0`). -/
theorem principal_unique {Ω : Set E} (hne : Ω.Nonempty) {T : ℝ} (hT : 0 < T)
    {a : E × ℝ → Matrix (Fin N) (Fin N) ℝ} {b p : E × ℝ → E} {c p0 : E × ℝ → ℝ} {l₁ l₂ : ℝ}
    (h₁ : IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 l₁)
    (h₂ : IsPeriodicParabolicPrincipalEigenvalue Ω T a b c p p0 l₂) : l₁ = l₂ := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨φ, hφ, hpos, -⟩ := h₂
  obtain ⟨-, -, -, -, -, -, h4⟩ := h₁
  have hX : ((x, T) : E × ℝ) ∈ closure Ω ×ˢ Icc 0 T := ⟨subset_closure hx, hT.le, le_rfl⟩
  exact (h4 l₂ φ hφ (fun X hX => (hpos X hX).le)
    ⟨(x, T), ⟨hx, hT, le_rfl⟩, (hpos _ hX).ne'⟩).symm

end ReactionDiffusionLib.LamLou.Internal.Ch02Comp

end
