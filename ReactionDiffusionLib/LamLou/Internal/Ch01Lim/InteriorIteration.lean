/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorGradient
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Interior `L_p` bounds of the gradient, uniform in the solution

For `w ∈ C^{2,1}(Ω × (0, 4))` with `|w| ≤ M` and `|w_t + Lw| ≤ M_F` (Lam–Lou, (1.1)), and a ball
`B̄_{R₀}(x₀) ⊆ K` (`K ⊆ Ω` compact, `R₀ ≤ 1`):

* `exists_gradient_Lp_bound`: `‖Dw‖_{L_p(Q_{R₀/2})} ≤ C` with `C` independent of `w` and `x₀`
  (cut-offs between `Q_ρ` and `Q_R`, the parabolic estimate with `λ ~ (R − ρ)^{-2}`, and the
  iteration lemma `le_of_iter`);
* `exists_W12_bound`: the `W^{1,2}_p` norms of `v₁ = η(t)ζ(x)w` (cut-off between `Q_{R₀/4}` and
  `Q_{R₀/2}`) are bounded by a constant independent of `w` and `x₀`.

## References

* K.-Y. Lam, Y. Lou, *Introduction to Reaction-Diffusion Equations*, Springer 2022, (1.1).
-/

public section

namespace ReactionDiffusionLib.LamLou.Internal.Ch01Lim

open Filter Set Topology MeasureTheory Metric ReactionDiffusionLib.ParabolicOblique
open ReactionDiffusionLib.LamLou.Internal.Ch01Gen
open ReactionDiffusionLib.LamLou.Internal.PrincipalEigen
open scoped ENNReal NNReal

variable {N : ℕ}

set_option hygiene false in
local notation "E" => EuclideanSpace ℝ (Fin N)

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b p : E → E} {c p0 : E → ℝ}

theorem eLpNorm_kL_indicator_lt_top {S : Set (E × ℝ)} (hS : IsCompact S) (q : ℝ≥0∞) :
    eLpNorm (kL (S.indicator 1)) q (volume.restrict (parabolicCyl Ω ⊥)) < ∞ := by
  refine (eLpNorm_mono_measure _ Measure.restrict_le_self).trans_lt ?_
  rw [eLpNorm_kL]
  have e : (fun X => ((S.indicator 1 X : ℝ) : ℂ)) = S.indicator (fun _ => (1 : ℂ)) := by
    funext X
    by_cases hX : X ∈ S <;> simp [hX]
  rw [e]
  exact (memLp_indicator_const q hS.isClosed.measurableSet.nullMeasurableSet (1 : ℂ)
    (Or.inr hS.measure_lt_top.ne)).eLpNorm_lt_top

theorem stCyl_subset_window {x₀ : E} {r R₀ : ℝ} {K : Set E} (hr : r ≤ R₀) (hR₀1 : R₀ ≤ 1)
    (hball : closedBall x₀ R₀ ⊆ K) (hKΩ : K ⊆ Ω) : stCyl x₀ r ⊆ Ω ×ˢ Ioo (0 : ℝ) 4 :=
  fun _ hX => mem_window_of_mem_stCyl hR₀1 hball hKΩ (stCyl_mono x₀ hr hX)

/-- The constants of one cut-off step. -/
theorem exists_step_data (hset : IsObliqueEllipticSetting Ω a b c p p0) :
    ∃ Kc Cc : ℝ, 0 ≤ Kc ∧ 0 ≤ Cc ∧ (∀ x ∈ Ω, (∀ i j, |a x i j| ≤ Kc) ∧ ‖b x‖ ≤ Kc) ∧
      ∀ (x₀ : E) (ρ R : ℝ), 0 ≤ ρ → ρ < R →
        (∀ y : E, ‖fderiv ℝ (radCutoff x₀ ρ R) y‖ ≤ Cc / (R - ρ) ∧
          ‖fderiv ℝ (fderiv ℝ (radCutoff x₀ ρ R)) y‖ ≤ Cc / (R - ρ) ^ 2) ∧
        ∀ t : ℝ, ‖fderiv ℝ (radCutoff (2 : ℝ) ρ R) t‖ ≤ Cc / (R - ρ) := by
  obtain ⟨Kc, hKc0, hKc⟩ := setting_exists_coeff_bound hset
  obtain ⟨Cz, hCz0, hCz⟩ := exists_radCutoff_bound (F := E)
  obtain ⟨Ct, hCt0, hCt⟩ := exists_radCutoff_bound (F := ℝ)
  refine ⟨Kc, max Cz Ct, hKc0, le_max_of_le_left hCz0, fun x hx =>
    ⟨(hKc x (subset_closure hx)).1, (hKc x (subset_closure hx)).2.1⟩,
    fun x₀ ρ R hρ hρR => ⟨fun y => ⟨?_, ?_⟩, fun t => ?_⟩⟩
  · exact (hCz x₀ ρ R hρ hρR y).1.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (by linarith))
  · exact (hCz x₀ ρ R hρ hρR y).2.trans (div_le_div_of_nonneg_right (le_max_left _ _)
      (by positivity))
  · exact (hCt 2 ρ R hρ hρR t).1.trans (div_le_div_of_nonneg_right (le_max_right _ _)
      (by linarith))

/-- **Interior `L_p` bound of the gradient**, uniform in `w` and `x₀`. -/
theorem exists_gradient_Lp_bound (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp_C1 : ∃ P : E → E, ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {q : ℝ≥0∞} (hq : 1 < q) (hq' : q < ∞)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1) {M MF : ℝ} (hM0 : 0 ≤ M) (hMF0 : 0 ≤ MF) :
    ∃ C : ℝ, ∀ (w : E × ℝ → ℝ) (x₀ : E), closedBall x₀ R₀ ⊆ K →
      IsC21On (Ω ×ˢ Ioo (0 : ℝ) 4) w → (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4, |w X| ≤ M) →
      (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4,
        |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ MF) →
      eLpNorm (kL ((stCyl x₀ (R₀ / 2)).indicator (gN w))) q
        (volume.restrict (parabolicCyl Ω ⊥)) ≤ ENNReal.ofReal C := by
  obtain ⟨lam0, hlam0, N0, hstep⟩ := exists_step_estimate hset hN hp_C1 hK hKΩ hq hq'
  obtain ⟨Kc, Cc, hKc0, hCc0, hKc, hcut⟩ := exists_step_data hset
  have hΩo : IsOpen Ω := setting_isOpen hset
  have ha : ContinuousOn a Ω := hset.2.1.mono subset_closure
  have hb : ContinuousOn b Ω := hset.2.2.1.mono subset_closure
  have hc : ContinuousOn c Ω := hset.2.2.2.1.mono subset_closure
  set S : Set (E × ℝ) := K ×ˢ Icc (1 : ℝ) 3 with hSdef
  have hSc : IsCompact S := hK.prod isCompact_Icc
  have hSm : MeasurableSet S := hSc.isClosed.measurableSet
  set μQ := volume.restrict (parabolicCyl Ω ⊥) with hμQ
  have hmS : eLpNorm (kL (S.indicator 1)) q μQ < ∞ := eLpNorm_kL_indicator_lt_top hSc q
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (eLpNorm (kL (S.indicator 1)) q μQ).toReal := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hm ▸ ENNReal.toReal_nonneg
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℝ, n0 = (N0 : ℝ) := ⟨_, rfl⟩
  have hn00 : 0 ≤ n0 := hn0 ▸ N0.coe_nonneg
  set C₂ : ℝ := 2 * N ^ 2 * Kc * Cc with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  set A : ℝ := n0 * m * (M * (2 * n0 * C₂ + 1) + Cc * (1 + N ^ 2 * Kc + N * Kc) * M) with hA
  set B : ℝ := n0 * m * (MF / Real.sqrt lam0 + M * Real.sqrt lam0) with hB
  have hA0 : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  refine ⟨12 * A / (R₀ - R₀ / 2) + 2 * B, fun w x₀ hball hw hM hMF => ?_⟩
  have hq1 : 1 ≤ q := hq.le
  have hwin : ∀ r, r ≤ R₀ → stCyl x₀ r ⊆ Ω ×ˢ Ioo (0 : ℝ) 4 := fun r hr =>
    stCyl_subset_window hr hR₀1 hball hKΩ
  set Φ : ℝ → ℝ≥0∞ := fun r => eLpNorm (kL ((stCyl x₀ r).indicator (gN w))) q μQ with hΦ
  have hmeasΦ : ∀ r, r ≤ R₀ →
      AEStronglyMeasurable (kL ((stCyl x₀ r).indicator (gN w))) μQ := fun r hr =>
    (measurable_kL (measurable_indicator_gN hw (isOpen_stCyl x₀ r)
      (hwin r hr))).aestronglyMeasurable
  have hind0 : ∀ r X, 0 ≤ (stCyl x₀ r).indicator (gN w) X := fun r X =>
    indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) X
  have hmono : ∀ r r', r ≤ r' → r' ≤ R₀ → Φ r ≤ Φ r' := fun r r' hrr hr' =>
    eLpNorm_mono (hmeasΦ r (hrr.trans hr')) fun z => by
      rw [norm_kL, norm_kL, abs_of_nonneg (hind0 _ _), abs_of_nonneg (hind0 _ _)]
      exact indicator_le_indicator_of_subset (stCyl_mono x₀ hrr)
        (fun _ => Real.sqrt_nonneg _) _
  -- finiteness at `R₀`
  have hT : IsCompact (closedBall x₀ R₀ ×ˢ Icc (2 - R₀) (2 + R₀)) :=
    (isCompact_closedBall x₀ R₀).prod isCompact_Icc
  have hTV : closedBall x₀ R₀ ×ˢ Icc (2 - R₀) (2 + R₀) ⊆ Ω ×ˢ Ioo (0 : ℝ) 4 := fun X hX =>
    ⟨hKΩ (hball hX.1), by linarith [hX.2.1], by linarith [hX.2.2]⟩
  obtain ⟨G, hG⟩ := hT.exists_bound_of_continuousOn ((continuousOn_gN hw).mono hTV)
  have hfinR₀ : Φ R₀ < ∞ := by
    refine (eLpNorm_mono (g := kL (fun X => |G| * S.indicator 1 X)) (hmeasΦ R₀ le_rfl)
      fun z => ?_).trans_lt ?_
    · rw [norm_kL, norm_kL, abs_of_nonneg (hind0 _ _)]
      dsimp only
      by_cases hX : ((WithLp.toLp 2 z.2, -z.1) : E × ℝ) ∈ stCyl x₀ R₀
      · rw [indicator_of_mem hX, indicator_of_mem (stCyl_subset hR₀1 hball hX), Pi.one_apply,
          mul_one, abs_abs]
        have hXT : ((WithLp.toLp 2 z.2, -z.1) : E × ℝ) ∈
            closedBall x₀ R₀ ×ˢ Icc (2 - R₀) (2 + R₀) :=
          ⟨ball_subset_closedBall hX.1, hX.2.1.le, hX.2.2.le⟩
        exact (le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans
          ((hG _ hXT).trans (le_abs_self _)))
      · rw [indicator_of_notMem hX]
        exact abs_nonneg _
    · rw [kL_const_mul, eLpNorm_const_smul]
      exact ENNReal.mul_lt_top eNorm_lt_top hmS
  have hfin : ∀ r, r ≤ R₀ → Φ r < ∞ := fun r hr =>
    (hmono r R₀ hr le_rfl).trans_lt hfinR₀
  -- one step
  have hstep' : ∀ ρ R, R₀ / 2 ≤ ρ → ρ < R → R ≤ R₀ →
      (Φ ρ).toReal ≤ (Φ R).toReal / 2 + A / (R - ρ) + B := by
    intro ρ R hρ hρR hRR
    have hρ0 : 0 ≤ ρ := by linarith
    set δ := R - ρ with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    have hR1 : R ≤ 1 := hRR.trans hR₀1
    have hballR : closedBall x₀ R ⊆ K := (closedBall_subset_closedBall hRR).trans hball
    set s : ℝ := Real.sqrt lam0 + (2 * n0 * C₂ + 1) / δ with hs
    have hsl : Real.sqrt lam0 ≤ s := by
      have : 0 ≤ (2 * n0 * C₂ + 1) / δ := by positivity
      rw [hs]; linarith
    have hsqrt0 : 0 < Real.sqrt lam0 := Real.sqrt_pos.2 hlam0
    have hs0 : 0 < s := hsqrt0.trans_le hsl
    have hsδ : (2 * n0 * C₂ + 1) / δ ≤ s := by rw [hs]; linarith
    have hlam : lam0 ≤ s ^ 2 := by
      have := pow_le_pow_left₀ hsqrt0.le hsl 2
      rwa [Real.sq_sqrt hlam0.le] at this
    set v := cutV x₀ ρ R w with hv
    have hvC := isC21On_cutV (x₀ := x₀) hw hρ0 hρR (hwin R hRR)
    have hvc : HasCompactSupport v := hasCompactSupport_cutV hρ0 hρR
    have hvK : ∀ X ∈ tsupport v, X.1 ∈ K := fun X hX =>
      (stCyl_subset hR1 hballR (tsupport_cutV_subset_stCyl hρ0 hρR hX)).1
    have est := hstep (s ^ 2) hlam v hvC hvc hvK
    rw [Real.sqrt_sq hs0.le] at est
    have hgrad : ENNReal.ofReal s * Φ ρ ≤ ENNReal.ofReal s *
        eLpNorm (gradNorm (fun i => kL (cX v i))) q μQ := by
      gcongr
      refine eLpNorm_mono_real (hmeasΦ ρ (by linarith)) fun z => ?_
      rw [norm_kL, gradNorm_kL, abs_of_nonneg (hind0 _ _)]
      exact indicator_gN_le_gN_cutV hw hρ0 hρR (hwin ρ (by linarith)) _
    have hop := eLpNorm_kOp_cutV_le (lam := s ^ 2) hq1 hΩo ha hb hc hρ0 hρR hR1 hballR hKΩ hw
      hM0 hM hMF0 hMF (sq_nonneg s) hKc0 hKc hCc0 (hcut x₀ ρ R hρ0 hρR).1
      (hcut x₀ ρ R hρ0 hρR).2 hSm (stCyl_subset hR1 hballR)
    have hE : ENNReal.ofReal s * Φ ρ ≤ (N0 : ℝ≥0∞) *
        (ENNReal.ofReal (MF + s ^ 2 * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / δ ^ 2) *
            eLpNorm (kL (S.indicator 1)) q μQ +
          ENNReal.ofReal (2 * N ^ 2 * Kc * Cc / δ) * Φ R) :=
      hgrad.trans ((le_add_self.trans le_self_add |>.trans est).trans
        (mul_le_mul_right hop _))
    have hfinR : Φ R < ∞ := hfin R hRR
    have hRHS : (N0 : ℝ≥0∞) *
        (ENNReal.ofReal (MF + s ^ 2 * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / δ ^ 2) *
            eLpNorm (kL (S.indicator 1)) q μQ +
          ENNReal.ofReal (2 * N ^ 2 * Kc * Cc / δ) * Φ R) ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
        ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmS.ne,
          ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR.ne⟩)
    have key := ENNReal.toReal_mono hRHS hE
    have hα1 : 0 ≤ MF + s ^ 2 * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / δ ^ 2 := by positivity
    have hα2 : 0 ≤ 2 * N ^ 2 * Kc * Cc / δ := by positivity
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hs0.le, ENNReal.toReal_mul,
      ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmS.ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinR.ne), ENNReal.toReal_mul,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal hα1, ENNReal.toReal_ofReal hα2,
      ENNReal.coe_toReal, ← hm, ← hn0] at key
    -- `key : s * (Φ ρ).toReal ≤ n0 * (α₁ * m + α₂ * (Φ R).toReal)`
    have hfR : 0 ≤ (Φ R).toReal := ENNReal.toReal_nonneg
    have h1 : n0 * (2 * N ^ 2 * Kc * Cc / δ * (Φ R).toReal) ≤ s * (Φ R).toReal / 2 := by
      have : n0 * (2 * N ^ 2 * Kc * Cc / δ) ≤ s / 2 := by
        rw [← hC₂, mul_div_assoc', div_le_div_iff₀ hδ0 two_pos]
        have := (div_le_iff₀ hδ0).1 hsδ
        nlinarith
      calc n0 * (2 * N ^ 2 * Kc * Cc / δ * (Φ R).toReal) =
          n0 * (2 * N ^ 2 * Kc * Cc / δ) * (Φ R).toReal := by ring
        _ ≤ s / 2 * (Φ R).toReal := by gcongr
        _ = s * (Φ R).toReal / 2 := by ring
    have h2 : n0 * (MF * m) ≤ s * (n0 * m * MF / Real.sqrt lam0) := by
      rw [mul_div_assoc', le_div_iff₀ hsqrt0]
      have : 0 ≤ n0 * m * MF := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hsl this]
    have h3 : n0 * (s ^ 2 * M * m) = s * (n0 * m * M * Real.sqrt lam0) +
        s * (n0 * m * M * (2 * n0 * C₂ + 1) / δ) := by
      rw [hs]; ring
    have h4 : n0 * (Cc * (1 + N ^ 2 * Kc + N * Kc) * M / δ ^ 2 * m) ≤
        s * (n0 * m * (Cc * (1 + N ^ 2 * Kc + N * Kc) * M) / δ) := by
      have hnc : 0 ≤ n0 * C₂ := mul_nonneg hn00 hC₂0
      have hsδ' : 1 / δ ≤ s := (div_le_div_of_nonneg_right (by linarith) hδ0.le).trans hsδ
      have hX : 0 ≤ n0 * m * (Cc * (1 + N ^ 2 * Kc + N * Kc) * M) / δ := by positivity
      calc n0 * (Cc * (1 + N ^ 2 * Kc + N * Kc) * M / δ ^ 2 * m) =
          1 / δ * (n0 * m * (Cc * (1 + N ^ 2 * Kc + N * Kc) * M) / δ) := by
            field_simp
        _ ≤ s * (n0 * m * (Cc * (1 + N ^ 2 * Kc + N * Kc) * M) / δ) := by gcongr
    have hmain : s * (Φ ρ).toReal ≤ s * ((Φ R).toReal / 2 + A / δ + B) := by
      rw [hA, hB]
      linear_combination key + h1 + h2 + h3 + h4
    exact le_of_mul_le_mul_left hmain hs0
  have hit := le_of_iter (f := fun r => (Φ r).toReal) (r₀ := R₀ / 2) (R₀ := R₀)
    (F := (Φ R₀).toReal) (by linarith) hA0 hB0
    (fun r hr => ENNReal.toReal_mono hfinR₀.ne (hmono r R₀ hr.2 le_rfl)) hstep'
  change Φ (R₀ / 2) ≤ _
  rw [← ENNReal.ofReal_toReal (hfin (R₀ / 2) (by linarith)).ne]
  exact ENNReal.ofReal_le_ofReal hit

/-- **Uniform `W^{1,2}_p` bounds** of `v₁ = η(t)ζ(x)w`, the cut-off between `Q_{R₀/4}` and
`Q_{R₀/2}`, on Krylov's carrier. -/
theorem exists_W12_bound (hset : IsObliqueEllipticSetting Ω a b c p p0) (hN : 0 < N)
    (hp_C1 : ∃ P : E → E, ContDiff ℝ 1 P ∧ EqOn p P (frontier Ω))
    {K : Set E} (hK : IsCompact K) (hKΩ : K ⊆ Ω) {q : ℝ≥0∞} (hq : 1 < q) (hq' : q < ∞)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hR₀1 : R₀ ≤ 1) {M MF : ℝ} (hM0 : 0 ≤ M) (hMF0 : 0 ≤ MF) :
    ∃ C : ℝ, ∀ (w : E × ℝ → ℝ) (x₀ : E), closedBall x₀ R₀ ⊆ K →
      IsC21On (Ω ×ˢ Ioo (0 : ℝ) 4) w → (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4, |w X| ≤ M) →
      (∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4,
        |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ MF) →
      eLpNorm (kL (fun X => -cT (cutV x₀ (R₀ / 4) (R₀ / 2) w) X)) q
          (volume.restrict (parabolicCyl Ω ⊥)) ≤ ENNReal.ofReal C ∧
        eLpNorm (Krylov.hessNorm (fun i j => kL (cXX (cutV x₀ (R₀ / 4) (R₀ / 2) w) i j))) q
          (volume.restrict (parabolicCyl Ω ⊥)) ≤ ENNReal.ofReal C ∧
        eLpNorm (gradNorm (fun i => kL (cX (cutV x₀ (R₀ / 4) (R₀ / 2) w) i))) q
          (volume.restrict (parabolicCyl Ω ⊥)) ≤ ENNReal.ofReal C ∧
        eLpNorm (kL (cutV x₀ (R₀ / 4) (R₀ / 2) w)) q
          (volume.restrict (parabolicCyl Ω ⊥)) ≤ ENNReal.ofReal C := by
  obtain ⟨Cg, hCg⟩ := exists_gradient_Lp_bound hset hN hp_C1 hK hKΩ hq hq' hR₀ hR₀1 hM0 hMF0
  obtain ⟨lam0, hlam0, N0, hstep⟩ := exists_step_estimate hset hN hp_C1 hK hKΩ hq hq'
  obtain ⟨Kc, Cc, hKc0, hCc0, hKc, hcut⟩ := exists_step_data hset
  have hΩo : IsOpen Ω := setting_isOpen hset
  have ha : ContinuousOn a Ω := hset.2.1.mono subset_closure
  have hb : ContinuousOn b Ω := hset.2.2.1.mono subset_closure
  have hc : ContinuousOn c Ω := hset.2.2.2.1.mono subset_closure
  set S : Set (E × ℝ) := K ×ˢ Icc (1 : ℝ) 3 with hSdef
  have hSc : IsCompact S := hK.prod isCompact_Icc
  set μQ := volume.restrict (parabolicCyl Ω ⊥) with hμQ
  have hmS : eLpNorm (kL (S.indicator 1)) q μQ < ∞ := eLpNorm_kL_indicator_lt_top hSc q
  set T : ℝ≥0∞ := (N0 : ℝ≥0∞) *
    (ENNReal.ofReal (MF + lam0 * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / (R₀ / 2 - R₀ / 4) ^ 2) *
        eLpNorm (kL (S.indicator 1)) q μQ +
      ENNReal.ofReal (2 * N ^ 2 * Kc * Cc / (R₀ / 2 - R₀ / 4)) * ENNReal.ofReal Cg) with hT
  have hTt : T ≠ ∞ := ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmS.ne,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩)
  have hs0 : ENNReal.ofReal (Real.sqrt lam0) ≠ 0 := by
    simpa using Real.sqrt_pos.2 hlam0
  have hl0 : ENNReal.ofReal lam0 ≠ 0 := by simpa using hlam0
  set Tot : ℝ≥0∞ := T + T / ENNReal.ofReal (Real.sqrt lam0) + T / ENNReal.ofReal lam0 with hTot
  have hTott : Tot ≠ ∞ := ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2
    ⟨hTt, ENNReal.div_ne_top hTt hs0⟩, ENNReal.div_ne_top hTt hl0⟩
  refine ⟨Tot.toReal, fun w x₀ hball hw hM hMF => ?_⟩
  rw [ENNReal.ofReal_toReal hTott]
  have hρ0 : (0 : ℝ) ≤ R₀ / 4 := by positivity
  have hρR : R₀ / 4 < R₀ / 2 := by linarith
  have hR1 : R₀ / 2 ≤ 1 := by linarith
  have hballR : closedBall x₀ (R₀ / 2) ⊆ K :=
    (closedBall_subset_closedBall (by linarith)).trans hball
  have hwin : stCyl x₀ (R₀ / 2) ⊆ Ω ×ˢ Ioo (0 : ℝ) 4 :=
    stCyl_subset_window (by linarith) hR₀1 hball hKΩ
  set v := cutV x₀ (R₀ / 4) (R₀ / 2) w with hv
  have hvC := isC21On_cutV (x₀ := x₀) hw hρ0 hρR hwin
  have hvc : HasCompactSupport v := hasCompactSupport_cutV hρ0 hρR
  have hvK : ∀ X ∈ tsupport v, X.1 ∈ K := fun X hX =>
    (stCyl_subset hR1 hballR (tsupport_cutV_subset_stCyl hρ0 hρR hX)).1
  have est := hstep lam0 le_rfl v hvC hvc hvK
  have hop := eLpNorm_kOp_cutV_le (lam := lam0) hq.le hΩo ha hb hc hρ0 hρR hR1 hballR hKΩ hw
    hM0 hM hMF0 hMF hlam0.le hKc0 hKc hCc0 (hcut x₀ _ _ hρ0 hρR).1 (hcut x₀ _ _ hρ0 hρR).2
    hSc.isClosed.measurableSet (stCyl_subset hR1 hballR)
  have hgr := hCg w x₀ hball hw hM hMF
  have hall := est.trans (mul_le_mul_right (hop.trans (add_le_add_right
    (mul_le_mul_right hgr _) _)) _)
  -- `hall : (four terms) ≤ T`
  have h1 : eLpNorm (kL (fun X => -cT v X)) q μQ ≤ T :=
    (le_self_add.trans (le_self_add.trans le_self_add)).trans hall
  have h2 : eLpNorm (Krylov.hessNorm (fun i j => kL (cXX v i j))) q μQ ≤ T :=
    (le_add_self.trans (le_self_add.trans le_self_add)).trans hall
  have h3 : ENNReal.ofReal (Real.sqrt lam0) *
      eLpNorm (gradNorm (fun i => kL (cX v i))) q μQ ≤ T :=
    (le_add_self.trans le_self_add).trans hall
  have h4 : ENNReal.ofReal lam0 * eLpNorm (kL v) q μQ ≤ T := le_add_self.trans hall
  have h3' : eLpNorm (gradNorm (fun i => kL (cX v i))) q μQ ≤
      T / ENNReal.ofReal (Real.sqrt lam0) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hs0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h3
  have h4' : eLpNorm (kL v) q μQ ≤ T / ENNReal.ofReal lam0 := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hl0) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
    exact h4
  refine ⟨h1.trans ?_, h2.trans ?_, h3'.trans ?_, h4'.trans ?_⟩
  · exact le_self_add.trans le_self_add
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
