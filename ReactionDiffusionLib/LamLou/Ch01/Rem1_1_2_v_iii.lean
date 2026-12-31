/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsParabolicGenSupersolution
import ReactionDiffusionLib.Proof.LamLou_1_1_2_v_iii

/-!
# Gluing generalized supersolutions (Lam–Lou, Remark 1.1.2(5))

K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Remark
1.1.2(5) (p. 5). Let `A_1, A_2` be relatively open subsets of `Ω̄_T` with `Ω̄_T ⊂ A_1 ∪ A_2`.
If (a) each `u_i` (`i = 1, 2`) is a generalized subsolution of `u_t + L u = f(x, t, u, Du)` in
`A_i ∩ Ω_T`, and (b) `u_1 < u_2` on `(∂A_1) ∩ A_2 ∩ Ω_T` and `u_1 > u_2` on
`A_1 ∩ (∂A_2) ∩ Ω_T`, then the book states that `u = max{u_1, u_2}` lies in `C(Ω_T)` and is a
generalized subsolution of the same equation in `Ω_T`. It adds that the analogue holds for
subsolutions of `u_t + L u = f(x, t, u, Du)` in `A_i ∩ Ω_T` with `B = g` on `A_i ∩ SΩ_T`, and
for generalized supersolutions.

## Main statements

* `ReactionDiffusionLib.LamLou.lamlou_rem_1_1_2_v_iii`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022,
  Remark 1.1.2(5), p. 5.
-/

public section

namespace ReactionDiffusionLib.LamLou

open Set

-- FROZEN_ANCHOR_PREFIX_BEGIN
/-- **Lam–Lou, Remark 1.1.2(5)** (p. 5), third sentence, for supersolutions. Encoding: `A_i`
relatively open in `Ω̄_T` (`A_i = O_i ∩ Ω̄_T` with `O_i` open); `∂A_i` is the boundary relative to
`Ω̄_T`, i.e. `closure A_i \ A_i`; `u_i` continuous on `closure A_i ∩ Ω_T` (the
continuity premise of Definition 1.1.1 for `u_i` on `A_i ∩ Ω_T`, in the weaker form needed to
compare `u_1`, `u_2` on `∂A_i`); `u = max{u_1, u_2}` with `u_i := −∞` outside `A_i`, i.e. `u =
max{u_1, u_2}` on `A_1 ∩ A_2`, `u = u_1` on `A_1 \ A_2`, `u = u_2` on `A_2 \ A_1`. For
supersolutions: `min` and the reversed inequalities in b. -/
theorem lamlou_rem_1_1_2_v_iii {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
    {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
    {b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {c : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    {f : EuclideanSpace ℝ (Fin N) × ℝ → ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    {A₁ A₂ : Set (EuclideanSpace ℝ (Fin N) × ℝ)}
    (hA₁ : ∃ O : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen O ∧ A₁ = O ∩ (closure Ω ×ˢ Icc 0 T))
    (hA₂ : ∃ O : Set (EuclideanSpace ℝ (Fin N) × ℝ), IsOpen O ∧ A₂ = O ∩ (closure Ω ×ˢ Icc 0 T))
    (hcover : (closure Ω ×ˢ Icc 0 T) ⊆ A₁ ∪ A₂) {u₁ u₂ : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hu₁_cont : ContinuousOn u₁ (closure A₁ ∩ (Ω ×ˢ Ioc 0 T)))
    (hu₂_cont : ContinuousOn u₂ (closure A₂ ∩ (Ω ×ˢ Ioc 0 T)))
    (hu₁ : IsParabolicGenSupersolution (A₁ ∩ (Ω ×ˢ Ioc 0 T)) a b c f u₁)
    (hu₂ : IsParabolicGenSupersolution (A₂ ∩ (Ω ×ˢ Ioc 0 T)) a b c f u₂)
    (hb₁ : ∀ X ∈ (closure A₁ \ A₁) ∩ A₂ ∩ (Ω ×ˢ Ioc 0 T),
      u₂ X < u₁ X)
    (hb₂ : ∀ X ∈ A₁ ∩ (closure A₂ \ A₂) ∩ (Ω ×ˢ Ioc 0 T),
      u₁ X < u₂ X)
    {u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ} (hu₁₂ : ∀ X ∈ A₁ ∩ A₂, u X = min (u₁ X) (u₂ X))
    (hu₁' : ∀ X ∈ A₁ \ A₂, u X = u₁ X) (hu₂' : ∀ X ∈ A₂ \ A₁, u X = u₂ X) :
    ContinuousOn u (Ω ×ˢ Ioc 0 T) ∧
      IsParabolicGenSupersolution (Ω ×ˢ Ioc 0 T) a b c f u :=
-- FROZEN_ANCHOR_PROOF_BEGIN
  by exact ReactionDiffusionLib.Proof.lamlou_rem_1_1_2_v_iii
      hA₁ hA₂ hcover hu₁_cont hu₂_cont hu₁ hu₂ hb₁ hb₂ hu₁₂ hu₁' hu₂'
-- FROZEN_ANCHOR_PROOF_END
-- FROZEN_ANCHOR_SUFFIX_BEGIN

end ReactionDiffusionLib.LamLou

end
-- FROZEN_ANCHOR_SUFFIX_END
