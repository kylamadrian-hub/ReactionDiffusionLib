/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Coeff
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import ReactionDiffusionLib.LamLou.Internal.Ch02Eig.Periodic
import ReactionDiffusionLib.LamLou.Internal.Comparison.Weight
import ReactionDiffusionLib.ObliqueProblem.Internal.DomainBridge.Normal

/-!
# Hypotheses of the strong positivity lemma from those of Theorem 2.1.1 (internal)

`exists_posHyp`: under the hypotheses of Lam–Lou, Theorem 2.1.1 (`N ≥ 1`), the coefficients
`symmT a, b, c` and any boundary coefficients `pt, p0t` equal to `p, p⁰` on `∂Ω × ℝ` satisfy the
hypotheses of `Ch02Evol.IsEvolSol.pos` (the format of `huska_lem_3_2_pos`) on
`(0, T)`: ellipticity `lam0`, bounds `Λ`, measurability, the normalised obliqueness
`κ ‖p‖ ≤ ⟪p, −n_in⟫`, `κ ≤ ‖p‖`, `0 ≤ p⁰ ≤ Λ ⟪p, −n_in⟫`, and the modulus
`ω(r) = L (r + r^θ)` of `p, p⁰`.
-/

@[expose] public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch02Eig

open MeasureTheory Set Filter Topology TauCeti TauCeti.PDE
open scoped RealInnerProductSpace

variable {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} {T : ℝ}
  {a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ}
  {b p : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
  {c p0 : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}

/-- **Hypotheses of strong positivity** (see the module docstring). -/
theorem exists_posHyp (hN : 0 < N) (hset : IsParabolicObliqueSetting Ω T a b c p p0)
    (hper : ∀ x ∈ closure Ω, ∀ t : ℝ,
      a (x, t + T) = a (x, t) ∧ b (x, t + T) = b (x, t) ∧ c (x, t + T) = c (x, t))
    (hpper : ∀ x ∈ frontier Ω, ∀ t : ℝ, p (x, t + T) = p (x, t) ∧ p0 (x, t + T) = p0 (x, t))
    (hp : ∃ θ L : ℝ, 1 / 2 < θ ∧ θ ≤ 1 ∧ ∀ x ∈ frontier Ω, ∀ y ∈ frontier Ω, ∀ t s : ℝ,
      ‖p (x, t) - p (y, s)‖ ≤ L * (dist x y + |t - s| ^ θ) ∧
        |p0 (x, t) - p0 (y, s)| ≤ L * (dist x y + |t - s| ^ θ))
    {pt : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N)}
    {p0t : EuclideanSpace ℝ (Fin N) × ℝ → ℝ}
    (hpt : ∀ X ∈ frontier Ω ×ˢ (univ : Set ℝ), pt X = p X ∧ p0t X = p0 X) :
    ∃ (lam0 Λ κ : ℝ) (ω : ℝ → ℝ), 0 < lam0 ∧ 0 < κ ∧ Tendsto ω (𝓝[>] 0) (𝓝 0) ∧
      (∀ X ∈ Ω ×ˢ Ioo 0 T, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, symmT a X i j * ξ i * ξ j) ∧
      (∀ X ∈ Ω ×ˢ Ioo 0 T, (∀ i j, |symmT a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) ∧
      (∀ i j, AEStronglyMeasurable (fun X => symmT a X i j)
        (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
      (∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict (Ω ×ˢ Ioo 0 T))) ∧
      AEStronglyMeasurable c (volume.restrict (Ω ×ˢ Ioo 0 T)) ∧
      (∀ X ∈ frontier Ω ×ˢ Ioc 0 T,
        κ * ‖pt X‖ ≤ ⟪pt X, -inwardUnitNormal Ω X.1⟫ ∧ κ ≤ ‖pt X‖ ∧
          0 ≤ p0t X ∧ p0t X ≤ Λ * ⟪pt X, -inwardUnitNormal Ω X.1⟫) ∧
      ∀ X ∈ frontier Ω ×ˢ Ioc 0 T, ∀ Y ∈ frontier Ω ×ˢ Ioc 0 T,
        ‖pt X - pt Y‖ ≤ ω (dist X Y) ∧ |p0t X - p0t Y| ≤ ω (dist X Y) := by
  obtain ⟨hac, hbc, hcc, ⟨Λ0, hΛ0, hbd⟩, lam0, hlam0, hell⟩ := coeff_facts hset hper
  obtain ⟨-, -, ⟨B, hB0, hB⟩, δ, hδ, hobl⟩ := boundary_facts hN hset hpper hp
  obtain ⟨θ, L, hθ, hθ1, hpL⟩ := hp
  have hθ0 : 0 < θ := by linarith
  have hα := Comparison.isC2AlphaDomain_of_smooth hset.1.1 hN
  have hΩo : IsOpen Ω := (isSmoothConnectedDomain_iff.mp hset.1.1).1.isOpen
  have hm : MeasurableSet (Ω ×ˢ Ioo (0 : ℝ) T) := hΩo.measurableSet.prod measurableSet_Ioo
  have hsub : Ω ×ˢ Ioo (0 : ℝ) T ⊆ closure Ω ×ˢ univ :=
    prod_mono subset_closure (subset_univ _)
  set κ := min δ (δ / (B + 1)) with hκ
  set Λ := max Λ0 (B / δ) with hΛ
  have hκ0 : 0 < κ := lt_min hδ (by positivity)
  -- `⟪p, −n_in⟫ ≤ ‖p‖` on the boundary (`‖n_in‖ = 1`)
  have hnorm : ∀ x ∈ frontier Ω, ‖-inwardUnitNormal Ω x‖ = 1 := fun x hx => by
    rw [← ObliqueProblem.c1OutwardNormal_eq_neg_inwardUnitNormal hα]
    exact norm_c1OutwardNormal hα.isC11Domain.isC1Domain hx
  refine ⟨lam0, Λ, κ, fun r => |L| * (r + r ^ θ), hlam0, hκ0, ?_, fun X hX ξ => ?_,
    fun X hX => ⟨fun i j => ?_, ?_, ?_⟩, fun i j => ?_, fun i => ?_, ?_, fun X hX => ?_,
    fun X hX Y hY => ?_⟩
  · have hc : ContinuousWithinAt (fun r : ℝ => |L| * (r + r ^ θ)) (Ioi 0) 0 := by
      refine (continuous_const.mul (continuous_id.add ?_)).continuousWithinAt
      exact continuous_id.rpow_const fun _ => Or.inr hθ0.le
    have := hc.tendsto
    simpa [Real.zero_rpow hθ0.ne'] using this
  · exact (hell X.1 hX.1 X.2 ξ).trans_eq (sum_symmT_quad a X (fun i => ξ i)).symm
  · have h1 := (hbd X.1 (subset_closure hX.1) X.2).1 i j
    have h2 := (hbd X.1 (subset_closure hX.1) X.2).1 j i
    rw [symmT_apply, abs_div, abs_two]
    have := abs_add_le (a X i j) (a X j i)
    have : Λ0 ≤ Λ := le_max_left _ _
    linarith
  · exact (hbd X.1 (subset_closure hX.1) X.2).2.1.trans (le_max_left _ _)
  · exact (hbd X.1 (subset_closure hX.1) X.2).2.2.trans (le_max_left _ _)
  · exact ((continuousOn_entry (continuousOn_symmT hac) i j).mono hsub).aestronglyMeasurable hm
  · exact (((PiLp.continuous_apply 2 (fun _ : Fin N => ℝ) i).comp_continuousOn hbc).mono
      hsub).aestronglyMeasurable hm
  · exact (hcc.mono hsub).aestronglyMeasurable hm
  · obtain ⟨hp1, hp2⟩ := hpt X ⟨hX.1, trivial⟩
    rw [hp1, hp2]
    have hlow := hobl X.1 hX.1 X.2
    have hBX := hB X.1 hX.1 X.2
    have hcs : ⟪p X, -inwardUnitNormal Ω X.1⟫ ≤ ‖p X‖ := by
      have := real_inner_le_norm (p X) (-inwardUnitNormal Ω X.1)
      rwa [hnorm X.1 hX.1, mul_one] at this
    have hpn : δ ≤ ‖p X‖ := hlow.trans hcs
    refine ⟨?_, (min_le_left _ _).trans hpn, ?_, ?_⟩
    · calc κ * ‖p X‖ ≤ δ / (B + 1) * ‖p X‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
        _ ≤ δ / (B + 1) * (B + 1) := mul_le_mul_of_nonneg_left (by linarith [hBX.1])
            (by positivity)
        _ = δ := div_mul_cancel₀ _ (by positivity)
        _ ≤ _ := hlow
    · exact forall_of_periodic_Icc (S := frontier Ω) (f := p0) hset.1.2.1
        (fun x hx t => (hpper x hx t).2) (P := fun _ v => 0 ≤ v)
        (fun x hx s hs => hset.2.2 (x, s) ⟨hx, hs⟩) X.1 hX.1 X.2
    · calc p0 X ≤ B := (le_abs_self _).trans hBX.2
        _ = B / δ * δ := (div_mul_cancel₀ _ hδ.ne').symm
        _ ≤ Λ * ⟪p X, -inwardUnitNormal Ω X.1⟫ :=
            mul_le_mul (le_max_right _ _) hlow hδ.le ((div_nonneg hB0 hδ.le).trans
              (le_max_right _ _))
  · obtain ⟨hp1, hp2⟩ := hpt X ⟨hX.1, trivial⟩
    obtain ⟨hq1, hq2⟩ := hpt Y ⟨hY.1, trivial⟩
    rw [hp1, hp2, hq1, hq2]
    have h := hpL X.1 hX.1 Y.1 hY.1 X.2 Y.2
    have hd1 : dist X.1 Y.1 ≤ dist X Y := by rw [Prod.dist_eq]; exact le_max_left _ _
    have hd2 : |X.2 - Y.2| ^ θ ≤ dist X Y ^ θ := by
      refine Real.rpow_le_rpow (abs_nonneg _) ?_ hθ0.le
      rw [Prod.dist_eq, ← Real.dist_eq]; exact le_max_right _ _
    have hle : L * (dist X.1 Y.1 + |X.2 - Y.2| ^ θ) ≤ |L| * (dist X Y + dist X Y ^ θ) :=
      (mul_le_mul_of_nonneg_right (le_abs_self L) (add_nonneg dist_nonneg
        (Real.rpow_nonneg (abs_nonneg _) _))).trans
        (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg L))
    exact ⟨h.1.trans hle, h.2.trans hle⟩

end ReactionDiffusionLib.LamLou.Internal.Ch02Eig

end
