/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01KS.StrongLMP
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Lam–Lou, Theorem 1.2.7, in positive dimension (internal)

The statement of `ReactionDiffusionLib.LamLou.lamlou_thm_1_2_7` for `N > 0`, from
`strong_lmp_cyl`:

* the cylinders `B̄_{R'}(x₀) × [t₀ − δ − R'², t₀ − δ] ⊆ Q(X₀, R)`, `R' = (1 + r)R/2`, ratio
  `r' = 2r/(1 + r)` (so `r'R' = rR`), for `δ = δ₀/(m + 1)`, cover `Q(X₀, rR)` (a countable union
  reaches the open top `t < t₀`);
* the exponent `q = (N + 1)/(j + 1) ≤ p` with `j = ⌈(N + 1)/p⌉`, and Hölder's inequality
  `‖u⁺‖_{L^q(Q)} ≤ ‖u⁺‖_{L^p(Q)} |Q|^{1/q − 1/p}`, `|Q| = ω_N R^{N+2}`;
* the coefficients are continuous on `Q̄`, hence measurable on `Q`; continuity is used for
  nothing else.

## Main statements

* `ReactionDiffusionLib.LamLou.Internal.Ch01KS.lamlou_thm_1_2_7_pos`

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, Theorem
  1.2.7, p. 13.
-/

public section

noncomputable section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01KS

open MeasureTheory Set Filter Metric Module
open scoped ENNReal Topology

/-- The volume of the parabolic cylinder `B_R(x₀) × (t₀ − R², t₀)`. -/
theorem volume_cyl {N : ℕ} (hN : 0 < N) (x₀ : EuclideanSpace ℝ (Fin N)) (t₀ : ℝ) {R : ℝ}
    (hR : 0 < R) :
    volume (ball x₀ R ×ˢ Ioo (t₀ - R ^ 2) t₀) =
      ENNReal.ofReal (R ^ (N + 2) * (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin N)) := by
    refine ⟨⟨EuclideanSpace.single ⟨0, hN⟩ 1, 0, fun h => ?_⟩⟩
    have := congrArg (fun v : EuclideanSpace ℝ (Fin N) => v ⟨0, hN⟩) h
    simp at this
  have hω : volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.addHaar_ball _ _ hR.le,
    finrank_euclideanSpace_fin, Real.volume_Ioo,
    ← ENNReal.ofReal_toReal hω, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  ring

/-- **Lam–Lou, Theorem 1.2.7, for `N > 0`**: the statement of
`ReactionDiffusionLib.LamLou.lamlou_thm_1_2_7` under the extra hypothesis `0 < N`. -/
theorem lamlou_thm_1_2_7_pos {N : ℕ} (hN : 0 < N) (p : ℝ) (hp : 0 < p) (r : ℝ) (hr₀ : 0 < r)
    (hr₁ : r < 1) (R₀ : ℝ) (hR₀ : 0 < R₀) (lam0 Λ : ℝ) (hlam0 : 0 < lam0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (R : ℝ), 0 < R → R ≤ R₀ → ∀ (X₀ : EuclideanSpace ℝ (Fin N) × ℝ)
      (Q Qr : Set (EuclideanSpace ℝ (Fin N) × ℝ)),
      Q = {X | ‖X.1 - X₀.1‖ < R ∧ X₀.2 - R ^ 2 < X.2 ∧ X.2 < X₀.2} →
      Qr = {X | ‖X.1 - X₀.1‖ < r * R ∧ X₀.2 - (r * R) ^ 2 < X.2 ∧ X.2 < X₀.2} →
      ∀ (a : EuclideanSpace ℝ (Fin N) × ℝ → Matrix (Fin N) (Fin N) ℝ)
      (b : EuclideanSpace ℝ (Fin N) × ℝ → EuclideanSpace ℝ (Fin N))
      (c f u : EuclideanSpace ℝ (Fin N) × ℝ → ℝ),
      ContinuousOn a (closure Q) →
      ContinuousOn b (closure Q) →
      ContinuousOn c (closure Q) →
      (∀ X ∈ Q, ∀ ξ : EuclideanSpace ℝ (Fin N),
        lam0 * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, a X i j * ξ i * ξ j) →
      (∀ X ∈ Q, (∀ i j, |a X i j| ≤ Λ) ∧ ‖b X‖ ≤ Λ ∧ |c X| ≤ Λ) →
      LamLou.IsParabolicStrongSubsolution ((N : ℝ) + 1) Q a b c f u →
      ∀ᵐ X ∂(volume.restrict Qr),
        ENNReal.ofReal (u X) ≤ ENNReal.ofReal C *
          (ENNReal.ofReal (R ^ (-((N : ℝ) + 2) / p)) *
              eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p)
                (volume.restrict Q) +
            ENNReal.ofReal (R ^ ((N : ℝ) / ((N : ℝ) + 1))) *
              eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1))
                (volume.restrict Q)) := by
  set j : ℕ := ⌈((N : ℝ) + 1) / p⌉₊ with hj
  set q : ℝ := ((N : ℝ) + 1) / (j + 1) with hq
  have hq0 : 0 < q := by positivity
  have hqp : q ≤ p := by
    have h1 : ((N : ℝ) + 1) / p ≤ j := Nat.le_ceil _
    rw [hq, div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hp] at h1
    nlinarith
  set r' : ℝ := 2 * r / (1 + r) with hr'
  have hr'0 : 0 < r' := by positivity
  have hr'1 : r' < 1 := by rw [hr', div_lt_one (by positivity)]; linarith
  obtain ⟨C₁, hC₁, hcyl⟩ := strong_lmp_cyl (Λ := Λ) hN hlam0 hR₀ j hr'0 hr'1
  set ω : ℝ := (volume (ball (0 : EuclideanSpace ℝ (Fin N)) 1)).toReal with hω
  have hω0 : 0 < ω := ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne'
    measure_ball_lt_top.ne
  set e : ℝ := 1 / q - 1 / p with he
  have he0 : 0 ≤ e := by rw [he, sub_nonneg]; exact one_div_le_one_div_of_le hq0 hqp
  set K₁ : ℝ := ((1 + r) / 2) ^ (-((N : ℝ) + 2) / q) * ω ^ e with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  refine ⟨C₁ * (K₁ + 1), by positivity, ?_⟩
  intro R hR hRR₀ X₀ Q Qr hQ hQr a b c f u ha hb hc hell hbd hsub
  set R' : ℝ := (1 + r) * R / 2 with hR'
  have hR'0 : 0 < R' := by positivity
  have hR'R : R' < R := by rw [hR']; nlinarith
  have hR'R₀ : R' ≤ R₀ := hR'R.le.trans hRR₀
  have hr'R' : r' * R' = r * R := by rw [hr', hR']; field_simp
  -- `Q` is open
  have hcyl_open : ∀ ρ τ : ℝ, IsOpen {X : EuclideanSpace ℝ (Fin N) × ℝ |
      ‖X.1 - X₀.1‖ < ρ ∧ X₀.2 - τ < X.2 ∧ X.2 < X₀.2} := fun ρ τ =>
    (isOpen_lt (continuous_fst.sub continuous_const).norm continuous_const).inter
      ((isOpen_lt continuous_const continuous_snd).inter
        (isOpen_lt continuous_snd continuous_const))
  have hQo : IsOpen Q := by rw [hQ]; exact hcyl_open R (R ^ 2)
  have hQm : MeasurableSet Q := hQo.measurableSet
  have hQrm : MeasurableSet Qr := by
    rw [hQr]; exact (hcyl_open (r * R) ((r * R) ^ 2)).measurableSet
  -- measurability of the coefficients
  have haQ : ContinuousOn a Q := ha.mono subset_closure
  have hbQ : ContinuousOn b Q := hb.mono subset_closure
  have hcQ : ContinuousOn c Q := hc.mono subset_closure
  have ham : ∀ i k, AEStronglyMeasurable (fun X => a X i k) (volume.restrict Q) := fun i k =>
    ((by fun_prop : Continuous fun A : Matrix (Fin N) (Fin N) ℝ => A i k).comp_continuousOn
      haQ).aestronglyMeasurable hQm
  have hbm : ∀ i, AEStronglyMeasurable (fun X => b X i) (volume.restrict Q) := fun i =>
    ((by fun_prop : Continuous fun v : EuclideanSpace ℝ (Fin N) => v i).comp_continuousOn
      hbQ).aestronglyMeasurable hQm
  have hcm : AEStronglyMeasurable c (volume.restrict Q) := hcQ.aestronglyMeasurable hQm
  -- Hölder from `q` to `p`
  have humeas : AEStronglyMeasurable (fun X => max (u X) 0) (volume.restrict Q) := by
    obtain ⟨_, _, _, hW, _⟩ := hsub
    exact (continuous_id.max continuous_const).comp_aestronglyMeasurable
      (isW21pSobolev_re hW).1.aestronglyMeasurable
  have hvolQ : volume Q = ENNReal.ofReal (R ^ (N + 2) * ω) := by
    rw [← volume_cyl hN X₀.1 X₀.2 hR]
    congr 1
  have hHold : eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal q) (volume.restrict Q) ≤
      eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) *
        ENNReal.ofReal ((R ^ (N + 2) * ω) ^ e) := by
    refine (eLpNorm_le_eLpNorm_mul_rpow_measure_univ (ENNReal.ofReal_le_ofReal hqp)
      humeas).trans (le_of_eq ?_)
    rw [Measure.restrict_apply_univ, hvolQ, ENNReal.toReal_ofReal hq0.le,
      ENNReal.toReal_ofReal hp.le, ENNReal.ofReal_rpow_of_nonneg (by positivity) he0]
  -- the bound on every cylinder
  set Uq := eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal q) (volume.restrict Q) with hUq
  set Up := eLpNorm (fun X => max (u X) 0) (ENNReal.ofReal p) (volume.restrict Q) with hUp
  set Ff := eLpNorm f (ENNReal.ofReal ((N : ℝ) + 1)) (volume.restrict Q) with hFf
  set B : ℝ≥0∞ := ENNReal.ofReal C₁ * (ENNReal.ofReal (R' ^ (-((N : ℝ) + 2) / q)) * Uq +
      ENNReal.ofReal (R' ^ ((N : ℝ) / (N + 1))) * Ff) with hB
  have hBT : B ≤ ENNReal.ofReal (C₁ * (K₁ + 1)) *
      (ENNReal.ofReal (R ^ (-((N : ℝ) + 2) / p)) * Up +
        ENNReal.ofReal (R ^ ((N : ℝ) / ((N : ℝ) + 1))) * Ff) := by
    have hpow : R' ^ (-((N : ℝ) + 2) / q) * (R ^ (N + 2) * ω) ^ e =
        K₁ * R ^ (-((N : ℝ) + 2) / p) := by
      rw [hR', show (1 + r) * R / 2 = (1 + r) / 2 * R by ring,
        Real.mul_rpow (by positivity) hR.le, Real.mul_rpow (by positivity) hω0.le,
        ← Real.rpow_natCast R (N + 2), ← Real.rpow_mul hR.le, hK₁]
      have : R ^ (-((N : ℝ) + 2) / q) * R ^ (((N + 2 : ℕ) : ℝ) * e) =
          R ^ (-((N : ℝ) + 2) / p) := by
        rw [← Real.rpow_add hR, he]
        congr 1
        push_cast
        field_simp
        ring
      calc ((1 + r) / 2) ^ (-((N : ℝ) + 2) / q) * R ^ (-((N : ℝ) + 2) / q) *
            (R ^ (((N + 2 : ℕ) : ℝ) * e) * ω ^ e)
          = ((1 + r) / 2) ^ (-((N : ℝ) + 2) / q) * ω ^ e *
            (R ^ (-((N : ℝ) + 2) / q) * R ^ (((N + 2 : ℕ) : ℝ) * e)) := by ring
        _ = _ := by rw [this]
    have h1 : ENNReal.ofReal (R' ^ (-((N : ℝ) + 2) / q)) * Uq ≤
        ENNReal.ofReal K₁ * (ENNReal.ofReal (R ^ (-((N : ℝ) + 2) / p)) * Up) := by
      calc ENNReal.ofReal (R' ^ (-((N : ℝ) + 2) / q)) * Uq
          ≤ ENNReal.ofReal (R' ^ (-((N : ℝ) + 2) / q)) *
              (Up * ENNReal.ofReal ((R ^ (N + 2) * ω) ^ e)) := mul_le_mul_right hHold _
        _ = ENNReal.ofReal (R' ^ (-((N : ℝ) + 2) / q) * (R ^ (N + 2) * ω) ^ e) * Up := by
            rw [ENNReal.ofReal_mul (by positivity)]; ring
        _ = ENNReal.ofReal K₁ * (ENNReal.ofReal (R ^ (-((N : ℝ) + 2) / p)) * Up) := by
            rw [hpow, ENNReal.ofReal_mul hK₁0]; ring
    have h2 : ENNReal.ofReal (R' ^ ((N : ℝ) / (N + 1))) ≤
        ENNReal.ofReal (R ^ ((N : ℝ) / ((N : ℝ) + 1))) :=
      ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hR'0.le hR'R.le (by positivity))
    rw [hB, ENNReal.ofReal_mul hC₁.le, mul_assoc]
    refine mul_le_mul_right ?_ _
    have hK1 : ENNReal.ofReal K₁ ≤ ENNReal.ofReal (K₁ + 1) :=
      ENNReal.ofReal_le_ofReal (by linarith)
    have hK2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (K₁ + 1) := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [mul_add]
    refine add_le_add (h1.trans (mul_le_mul_left hK1 _)) ?_
    calc ENNReal.ofReal (R' ^ ((N : ℝ) / (N + 1))) * Ff
        ≤ ENNReal.ofReal (R ^ ((N : ℝ) / ((N : ℝ) + 1))) * Ff := mul_le_mul_left h2 _
      _ ≤ _ := le_mul_of_one_le_left (zero_le) hK2
  -- the cylinders
  set δ₀ : ℝ := (R ^ 2 - R' ^ 2) / 2 with hδ₀
  have hδ₀0 : 0 < δ₀ := by rw [hδ₀]; nlinarith
  set Reg : ℕ → Set (EuclideanSpace ℝ (Fin N) × ℝ) := fun m =>
    ball X₀.1 (r' * R') ×ˢ Ioc (X₀.2 - δ₀ / (m + 1) - R' ^ 2 + R' ^ 2 - (r' * R') ^ 2)
      (X₀.2 - δ₀ / (m + 1) - R' ^ 2 + R' ^ 2) with hReg
  have hall : ∀ m : ℕ, ∀ᵐ X ∂(volume.restrict Qr), X ∈ Reg m → ENNReal.ofReal (u X) ≤ B := by
    intro m
    have hδm : δ₀ / (m + 1) ≤ δ₀ := div_le_self hδ₀0.le (by linarith [(m.cast_nonneg : (0:ℝ) ≤ m)])
    have hδm0 : 0 < δ₀ / (m + 1) := by positivity
    have hCyl : closedBall X₀.1 R' ×ˢ Icc (X₀.2 - δ₀ / (m + 1) - R' ^ 2)
        (X₀.2 - δ₀ / (m + 1) - R' ^ 2 + R' ^ 2) ⊆ Q := by
      intro X hX
      rw [hQ]
      refine ⟨?_, ?_, ?_⟩
      · have := mem_closedBall.mp hX.1
        rw [dist_eq_norm] at this
        linarith
      · nlinarith [hX.2.1]
      · linarith [hX.2.2]
    have h := hcyl R' (X₀.2 - δ₀ / (m + 1) - R' ^ 2) X₀.1 Q a b c f u hR'0 hR'R₀ hQo hCyl hell
      hbd ham hbm hcm hsub
    have hRegm : MeasurableSet (Reg m) := measurableSet_ball.prod measurableSet_Ioc
    exact ae_restrict_of_ae ((ae_restrict_iff' hRegm).mp h)
  filter_upwards [ae_all_iff.mpr hall, ae_restrict_mem hQrm] with X hX hXQr
  rw [hQr] at hXQr
  obtain ⟨hx, ht1, ht2⟩ := hXQr
  set m : ℕ := ⌈δ₀ / (X₀.2 - X.2)⌉₊ with hm
  have hgap : 0 < X₀.2 - X.2 := by linarith
  have hmδ : δ₀ / (m + 1) ≤ X₀.2 - X.2 := by
    have h1 : δ₀ / (X₀.2 - X.2) ≤ m := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hgap] at h1
    nlinarith
  refine (hX m ⟨?_, ?_, ?_⟩).trans hBT
  · rw [mem_ball, dist_eq_norm, hr'R']; exact hx
  · rw [hr'R']; nlinarith [hδ₀0, (show 0 < δ₀ / (m + 1) by positivity)]
  · linarith

end ReactionDiffusionLib.LamLou.Internal.Ch01KS

end
