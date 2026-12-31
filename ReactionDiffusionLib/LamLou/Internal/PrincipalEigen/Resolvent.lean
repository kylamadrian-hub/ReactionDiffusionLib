/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueEllipticSetting
public import ReactionDiffusionLib.LamLou.Ch01.IsObliqueStrongSolution
public import Mathlib.Topology.EMetricSpace.Lipschitz
import ReactionDiffusionLib.EllipticOblique.Internal.Frontier.ZeroClass
import TauCeti.MeasureTheory.Function.LocallyIntegrable
public import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.RealSolver
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Setting
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.ContRep
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.WeakDeriv
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.BoundaryTrace
import ReactionDiffusionLib.LamLou.Internal.PrincipalEigen.Shift

/-!
# Strong solutions of `(L + k) v = f`, `B v = 0` for continuous `f`

Lam–Lou, proof of Theorem 1.3.6 (p. 16): "Given `f ∈ C(Ω̄)`, it is well-known that (1.25) has a
unique solution `v ∈ ∩_{p>1} W^{2,p}(Ω)`", after the shift of `c` by a large constant `k`.

The solution is taken from the `W^{2,q₀}` theory at the single exponent `q₀ = N + 3`, with
`k = max(λ₀(q₀), K + 1)` (`|c| ≤ K` on `Ω̄`). It lies in `W^{2,q}` for every `q < ∞`: for
`q > q₀` the `W^{2,q}` solution of the problem with the larger shift `λ' = max(k, λ₀(q))` and the
bounded right-hand side `−f − (λ' − k) ũ` (`ũ` the continuous representative) coincides a.e.
with it, by uniqueness at the exponent `q₀`. The continuous representatives of `v` and `D v`
(Sobolev embedding) make it a strong solution in the sense of `IsObliqueStrongSolution`, with the
boundary condition at every point of `∂Ω` (trace of a `W̊^1_{q₀}` function, `q₀ > N`), and `v` is
Hölder continuous of exponent `1/2` on `Ω̄`.

## Main statements

* `setting_exists_shift_solution`

## References

* K.-Y. Lam and Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, proof of
  Theorem 1.3.6, p. 16.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

open ReactionDiffusionLib.GilbargTrudinger ReactionDiffusionLib.EllipticOblique

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))}
  {a : EuclideanSpace ℝ (Fin N) → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) → ℝ}

/-- **Solvability of `(L + k) v = f`, `B v = 0`** (Lam–Lou, proof of Theorem 1.3.6, p. 16,
"(1.25) has a unique solution `v ∈ ∩_{p>1} W^{2,p}(Ω)`"). In the setting of §1.1 with `N ≥ 1`
and `p`, `p_0` Lipschitz on `∂Ω`, there is `k` with `c − k ≤ −1` on `Ω̄` such that every `f`
continuous on `Ω̄` has a strong solution `v` of `L v + k v = f` in `Ω`, `B v = 0` on `∂Ω`
(`IsObliqueStrongSolution` for the coefficient `c − k`), `v` is Hölder continuous on `Ω̄`
with an exponent `m > 0` independent of `f`, and `v` agrees a.e. with a `W^{2,q₀}` solution in
Krylov's class with the boundary condition in `W̊^1_{q₀}(Ω)` (`IsObliqueW2pSolution`), for an
exponent `q₀ ∈ (1, ∞)` independent of `f`. -/
theorem setting_exists_shift_solution (hset : IsObliqueEllipticSetting Ω a b c p p0)
    (hN : 0 < N) (hp : ∃ K : ℝ≥0, LipschitzOnWith K p (frontier Ω))
    (hp0 : ∃ K : ℝ≥0, LipschitzOnWith K p0 (frontier Ω)) :
    ∃ k : ℝ, (∀ x ∈ closure Ω, c x - k ≤ -1) ∧ ∃ q0 : ℝ≥0∞, 1 < q0 ∧ q0 < ∞ ∧
      ∃ m : ℝ, 0 < m ∧
      ∀ f : EuclideanSpace ℝ (Fin N) → ℝ, ContinuousOn f (closure Ω) →
        ∃ v : EuclideanSpace ℝ (Fin N) → ℝ,
          IsObliqueStrongSolution Ω a b (fun x => c x - k) p p0 v f ∧
          (∃ M : ℝ, ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, |v x - v y| ≤ M * dist x y ^ m) ∧
          ∃ (z : EuclideanSpace ℝ (Fin N) → ℝ) (Dz : Fin N → EuclideanSpace ℝ (Fin N) → ℝ)
            (D2z : Fin N → Fin N → EuclideanSpace ℝ (Fin N) → ℝ),
            IsObliqueW2pSolution q0 Ω a b c p p0 k z Dz D2z (fun x => -f x) ∧
            z =ᵐ[volume.restrict Ω] v := by
  have hΩo := setting_isOpen hset
  have hΩb := setting_isBounded hset
  have hΩv : volume Ω ≠ ∞ := hΩb.measure_lt_top.ne
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set r0 : ℝ := N + 3 with hr0
  set q0 : ℝ≥0∞ := ENNReal.ofReal r0 with hq0
  have hq01 : 1 < q0 := ENNReal.one_lt_ofReal.2 (by linarith)
  have hq0t : q0 < ∞ := ENNReal.ofReal_lt_top
  have hqN : (N : ℝ≥0∞) < q0 := by
    rw [hq0, ← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
    linarith
  obtain ⟨lam0, -, hS⟩ := setting_exists_w2pSolver hset hN hp hp0 hq01 hq0t
  obtain ⟨K, -, hKb⟩ := setting_exists_coeff_bound hset
  set k := max lam0 (K + 1) with hk
  -- the Hölder exponent `1/2`, from `W^{2,p'}` with `p' = 2(N + 2)/3`
  set p' : ℝ := 2 * (N + 2) / 3 with hp'
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hp'1 : 1 ≤ p' := by rw [hp', le_div_iff₀ (by norm_num)]; linarith
  have hp'r : p' ≤ r0 := by rw [hp', div_le_iff₀ (by norm_num)]; linarith
  have hm : 2 - (N + 2 : ℝ) / p' = 1 / 2 := by rw [hp']; field_simp; ring
  obtain ⟨Ch, hCh⟩ := exists_holderRep hN (setting_isC2Domain hset hN) hΩo hΩb hp'1
    (by rw [hm]; norm_num) (by rw [hm]; norm_num)
  refine ⟨k, fun x hx => ?_, q0, hq01, hq0t, 1 / 2, by norm_num, fun f hf => ?_⟩
  · have h1 := (abs_le.1 (hKb x hx).2.2).2
    have h2 := le_max_right lam0 (K + 1)
    linarith
  have hlk : lam0 ≤ k := le_max_left _ _
  obtain ⟨u, Du, D2u, hsol⟩ := (hS k hlk).1 (fun x => -f x)
    (hf.neg.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
      subset_closure q0)
  have hW0 := hsol.hasW2pWeakDerivs hΩb hq01.le
  have hWp' : HasW2pWeakDerivs Ω (ENNReal.ofReal p') u Du D2u :=
    hasW2pWeakDerivs_mono_exponent hΩb (ENNReal.one_le_ofReal.2 hp'1)
      (ENNReal.ofReal_le_ofReal hp'r) hW0
  obtain ⟨ũ, hũc, hũae, -, hũhol⟩ := hCh u Du D2u hWp'
  -- exponent independence (step 4)
  have hall : ∀ q : ℝ≥0∞, 1 < q → q < ∞ → HasW2pWeakDerivs Ω q u Du D2u := by
    intro q hq hqt
    rcases le_total q q0 with hle | hle
    · exact hasW2pWeakDerivs_mono_exponent hΩb hq.le hle hW0
    obtain ⟨lamq, -, hSq⟩ := setting_exists_w2pSolver hset hN hp hp0 hq hqt
    have hF'c : ContinuousOn (fun x => -f x - (max k lamq - k) * ũ x) (closure Ω) :=
      hf.neg.sub (continuousOn_const.mul hũc)
    obtain ⟨w, Dw, D2w, hw⟩ := (hSq (max k lamq) (le_max_right _ _)).1 _
      (hF'c.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
        subset_closure q)
    have hw0 := hw.mono_exponent hΩv hq01.le hle hqt.ne
    have hu' : IsObliqueW2pSolution q0 Ω a b c p p0 (max k lamq) u Du D2u
        (fun x => -f x - (max k lamq - k) * ũ x) := by
      obtain ⟨hK1, heq, hbc⟩ := hsol
      refine ⟨hK1, ?_, hbc⟩
      filter_upwards [heq, hũae] with x hx hx'
      rw [hx']
      linear_combination hx
    have hwu := (hS (max k lamq) (hlk.trans (le_max_left _ _))).2 u Du D2u w Dw D2w _
      (hF'c.memLp_restrict_of_subset_isCompact hΩb.isCompact_closure hΩo.measurableSet
        subset_closure q0) hu' hw0
    have hWq := hw.hasW2pWeakDerivs hΩb hq.le
    exact HasW2pWeakDerivs.congr_ae hWq hwu.symm
      (fun i => (HasW2pWeakDerivs.ae_eq_grad hΩo hWq hW0 hwu i).symm)
      (fun i j => (HasW2pWeakDerivs.ae_eq_hess hΩo hWq hW0 hwu i j).symm)
  -- continuous representative of the gradient
  obtain ⟨G, hGc, hGae⟩ := exists_gradRep hN (setting_isC2Domain hset hN) hΩo hΩb
    (q := r0) (by linarith) hW0
  refine ⟨ũ, ⟨hũc, G, D2u, fun q hq hqt => HasW2pWeakDerivs.congr_ae (hall q hq hqt) hũae
    hGae (fun _ _ => ae_eq_refl _), hGc, ?_, ?_⟩, ?_⟩
  · filter_upwards [hsol.2.1, hũae, ae_all_iff.2 hGae] with x hx hx' hG'
    rw [strongOp_sub_const]
    have : strongOp a b c ũ G D2u x = strongOp a b c u Du D2u x := by
      simp only [strongOp, hx', hG']
    rw [this, hx']
    linarith
  · obtain ⟨β', γ', hβL, hγL, hag, hZ⟩ := hsol.2.2
    have hZ' : IsW1pZeroOn q0 Ω (fun x => ((∑ i, β' i x * G i x + γ' x * ũ x : ℝ) : ℂ)) :=
      EllipticOblique.Internal.IsW1pZeroOn.congr_ae hZ (by
        filter_upwards [hũae, ae_all_iff.2 hGae] with x hx hG'
        simp only [hx, hG'])
    have hβc : ∀ i, ContinuousOn (β' i) (closure Ω) := fun i => by
      obtain ⟨L, hL⟩ := hβL i
      exact (LipschitzOnWith.of_dist_le_mul (K := L) fun x hx y hy => by
        rw [Real.dist_eq]; exact hL x hx y hy).continuousOn
    have hγc : ContinuousOn γ' (closure Ω) := by
      obtain ⟨L, hL⟩ := hγL
      exact (LipschitzOnWith.of_dist_le_mul (K := L) fun x hx y hy => by
        rw [Real.dist_eq]; exact hL x hx y hy).continuousOn
    have hcont : ContinuousOn (fun x => ((∑ i, β' i x * G i x + γ' x * ũ x : ℝ) : ℂ))
        (closure Ω) :=
      Complex.continuous_ofReal.comp_continuousOn
        ((continuousOn_finsetSum _ fun i _ => (hβc i).mul (hGc i)).add (hγc.mul hũc))
    intro x hx
    have h0 := eqOn_frontier_zero_of_isW1pZeroOn (setting_isC2AlphaDomain hset hN (α := 1)
      le_rfl) hqN hq0t.ne hZ' hcont x hx
    have h0' : ∑ i, β' i x * G i x + γ' x * ũ x = 0 := by exact_mod_cast h0
    obtain ⟨hβx, hγx⟩ := hag x hx
    simpa only [hβx, hγx] using h0'
  · rw [hm] at hũhol
    exact ⟨⟨_, hũhol⟩, u, Du, D2u, hsol, hũae.symm⟩

end ReactionDiffusionLib.LamLou.Internal.PrincipalEigen

end
