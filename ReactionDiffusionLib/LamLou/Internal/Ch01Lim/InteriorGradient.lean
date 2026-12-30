/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorEstimate
public import ReactionDiffusionLib.LamLou.Internal.Ch01Lim.InteriorCutoff
import ReactionDiffusionLib.ParabolicOblique.Internal.IVP.Reversal
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Interior `L_p` bounds by cut-offs

For `w ∈ C^{2,1}(Ω × (0, 4))` with `|w| ≤ M` and `|w_t + Lw| ≤ M_F` (Lam–Lou, (1.1)), and the
space-time cut-off `v = η(t) ζ(x) w` with `ζ = 1` near `B_ρ(x₀)`, `η = 1` near `(2 − ρ, 2 + ρ)`,
both vanishing near the complement of the radius-`R` sets:

* `abs_kOp_cutV_le`: a pointwise bound of `kOp v − λv` by `M_F`, `λM`, `M/(R − ρ)²` on the
  cylinder `Q_R` and `|Dw|/(R − ρ)` on `Q_R`;
* `eLpNorm_kOp_cutV_le`: the corresponding `L_p` bound on Krylov's carrier.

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

variable {Ω : Set E} {a : E → Matrix (Fin N) (Fin N) ℝ} {b : E → E} {c : E → ℝ}

theorem differentiable_radCutoff {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {y₀ : F} {ρ R : ℝ} : Differentiable ℝ (radCutoff y₀ ρ R) :=
  (contDiff_radCutoff (n := 1)).differentiable (by simp)

/-- The space-time cylinder `B_r(x₀) × (2 − r, 2 + r)`. -/
@[expose] noncomputable def stCyl (x₀ : E) (r : ℝ) : Set (E × ℝ) := ball x₀ r ×ˢ Ioo (2 - r) (2 + r)

/-- The cut-off function `η(t) ζ(x) w(x, t)`. -/
@[expose] noncomputable def cutV (x₀ : E) (ρ R : ℝ) (w : E × ℝ → ℝ) (X : E × ℝ) : ℝ :=
  radCutoff (2 : ℝ) ρ R X.2 * (radCutoff x₀ ρ R X.1 * w X)

theorem isOpen_stCyl (x₀ : E) (r : ℝ) : IsOpen (stCyl x₀ r) :=
  isOpen_ball.prod isOpen_Ioo

theorem stCyl_mono (x₀ : E) {r r' : ℝ} (h : r ≤ r') : stCyl x₀ r ⊆ stCyl x₀ r' :=
  prod_mono (ball_subset_ball h) (Ioo_subset_Ioo (by linarith) (by linarith))

theorem stCyl_subset {x₀ : E} {R : ℝ} {K : Set E} (hR1 : R ≤ 1) (hball : closedBall x₀ R ⊆ K) :
    stCyl x₀ R ⊆ K ×ˢ Icc 1 3 := fun X hX =>
  ⟨hball (ball_subset_closedBall hX.1), by linarith [hX.2.1], by linarith [hX.2.2]⟩

theorem mem_window_of_mem_stCyl {x₀ : E} {R : ℝ} {K : Set E} (hR1 : R ≤ 1)
    (hball : closedBall x₀ R ⊆ K) (hKΩ : K ⊆ Ω) {X : E × ℝ} (hX : X ∈ stCyl x₀ R) :
    X ∈ Ω ×ˢ Ioo (0 : ℝ) 4 := by
  have h := stCyl_subset hR1 hball hX
  exact ⟨hKΩ h.1, by linarith [h.2.1], by linarith [h.2.2]⟩

section CutV

variable {x₀ : E} {ρ R : ℝ} {w : E × ℝ → ℝ}

theorem tsupport_cutV_subset :
    tsupport (cutV x₀ ρ R w) ⊆
      tsupport (radCutoff x₀ ρ R) ×ˢ tsupport (radCutoff (2 : ℝ) ρ R) := by
  refine closure_minimal (fun X hX => ?_)
    ((isClosed_tsupport _).prod (isClosed_tsupport _))
  have hX' : radCutoff (2 : ℝ) ρ R X.2 * (radCutoff x₀ ρ R X.1 * w X) ≠ 0 := hX
  exact ⟨subset_tsupport _ (left_ne_zero_of_mul (right_ne_zero_of_mul hX')),
    subset_tsupport _ (left_ne_zero_of_mul hX')⟩

theorem tsupport_cutV_subset_stCyl (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    tsupport (cutV x₀ ρ R w) ⊆ stCyl x₀ R := by
  refine tsupport_cutV_subset.trans (prod_mono (tsupport_radCutoff_subset hρ hρR) ?_)
  rw [← Real.ball_eq_Ioo]
  exact tsupport_radCutoff_subset hρ hρR

theorem hasCompactSupport_cutV (hρ : 0 ≤ ρ) (hρR : ρ < R) :
    HasCompactSupport (cutV x₀ ρ R w) := by
  have h1 : IsCompact (tsupport (radCutoff x₀ ρ R)) :=
    (isCompact_closedBall x₀ R).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_radCutoff_subset hρ hρR).trans ball_subset_closedBall)
  have h2 : IsCompact (tsupport (radCutoff (2 : ℝ) ρ R)) :=
    (isCompact_closedBall (2 : ℝ) R).of_isClosed_subset (isClosed_tsupport _)
      ((tsupport_radCutoff_subset hρ hρR).trans ball_subset_closedBall)
  exact (h1.prod h2).of_isClosed_subset (isClosed_tsupport _) tsupport_cutV_subset

theorem isC21On_cutV {V : Set (E × ℝ)} (hw : IsC21On V w) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    (hV : stCyl x₀ R ⊆ V) : IsC21On univ (cutV x₀ ρ R w) := by
  have h : IsC21On V (cutV x₀ ρ R w) :=
    IsC21On.time_mul (IsC21On.space_mul hw contDiff_radCutoff) contDiff_radCutoff
  exact IsC21On.univ_of_tsupport_subset h ((tsupport_cutV_subset_stCyl hρ hρR).trans hV)

end CutV

section Sums

theorem abs_sum_le_card_mul {f : Fin N → ℝ} {B : ℝ} (h : ∀ i, |f i| ≤ B) :
    |∑ i, f i| ≤ N * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => h i).trans ?_)
  simp

theorem abs_sum_sum_le_card_mul {f : Fin N → Fin N → ℝ} {B : ℝ} (h : ∀ i j, |f i j| ≤ B) :
    |∑ i, ∑ j, f i j| ≤ N ^ 2 * B := by
  refine (abs_sum_le_card_mul fun i => abs_sum_le_card_mul fun j => h i j).trans ?_
  rw [sq, mul_assoc]

end Sums

theorem abs_fderiv_single_le {f : E → ℝ} (y : E) (i : Fin N) :
    |fderiv ℝ f y (EuclideanSpace.single i 1)| ≤ ‖fderiv ℝ f y‖ := by
  have h := (fderiv ℝ f y).le_opNorm (EuclideanSpace.single i 1)
  rwa [PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs] at h

theorem abs_fderiv_fderiv_single_le {f : E → ℝ} (y : E) (i j : Fin N) :
    |fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)| ≤
      ‖fderiv ℝ (fderiv ℝ f) y‖ := by
  have h := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (EuclideanSpace.single j 1)
    (EuclideanSpace.single i 1)
  rwa [PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
    Real.norm_eq_abs] at h

theorem abs_deriv_le_norm_fderiv {f : ℝ → ℝ} (t : ℝ) : |deriv f t| ≤ ‖fderiv ℝ f t‖ := by
  have h := (fderiv ℝ f t).le_opNorm 1
  rw [norm_one, mul_one] at h
  rw [← Real.norm_eq_abs]
  exact h

theorem abs_symmPart_le {Kc : ℝ} {x : E} (h : ∀ i j, |a x i j| ≤ Kc) (i j : Fin N) :
    |symmPart a x i j| ≤ Kc := by
  rw [symmPart_apply, abs_div, abs_two]
  have := abs_add_le (a x i j) (a x j i)
  linarith [h i j, h j i]

theorem abs_apply_le_norm (v : E) (i : Fin N) : |v i| ≤ ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le v i

section Bound

variable {x₀ : E} {ρ R : ℝ} {w : E × ℝ → ℝ} {K : Set E}

/-- **Pointwise bound** of `kOp v − λv` for the cut-off `v = η(t)ζ(x)w`. -/
theorem abs_kOp_cutV_le {M MF lam Kc Cc : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ < R) (hR1 : R ≤ 1)
    (hball : closedBall x₀ R ⊆ K) (hKΩ : K ⊆ Ω) (hw : IsC21On (Ω ×ˢ Ioo (0 : ℝ) 4) w)
    (hM : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4, |w X| ≤ M)
    (hMF : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4,
      |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ MF)
    (hlam : 0 ≤ lam) (hKc0 : 0 ≤ Kc) (hKc : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ Kc) ∧ ‖b x‖ ≤ Kc)
    (hCc0 : 0 ≤ Cc) (hζ : ∀ y : E, ‖fderiv ℝ (radCutoff x₀ ρ R) y‖ ≤ Cc / (R - ρ) ∧
      ‖fderiv ℝ (fderiv ℝ (radCutoff x₀ ρ R)) y‖ ≤ Cc / (R - ρ) ^ 2)
    (hη : ∀ t : ℝ, ‖fderiv ℝ (radCutoff (2 : ℝ) ρ R) t‖ ≤ Cc / (R - ρ)) (X : E × ℝ) :
    |kOp a b c (cutV x₀ ρ R w) X - lam * cutV x₀ ρ R w X| ≤
      (MF + lam * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / (R - ρ) ^ 2) *
          (stCyl x₀ R).indicator 1 X +
        2 * N ^ 2 * Kc * Cc / (R - ρ) * (stCyl x₀ R).indicator (gN w) X := by
  by_cases hX : X ∈ stCyl x₀ R
  swap
  · have hX' : X ∉ tsupport (cutV x₀ ρ R w) := fun h => hX (tsupport_cutV_subset_stCyl hρ hρR h)
    simp [indicator_of_notMem hX, kOp_eq_zero_of_notMem hX', image_eq_zero_of_notMem_tsupport hX']
  rw [indicator_of_mem hX, indicator_of_mem hX, Pi.one_apply, mul_one]
  have hXV := mem_window_of_mem_stCyl hR1 hball hKΩ hX
  have hcv : cutV x₀ ρ R w = fun X => radCutoff (2 : ℝ) ρ R X.2 * (radCutoff x₀ ρ R X.1 * w X) :=
    rfl
  rw [hcv]
  set ζ := radCutoff x₀ ρ R with hζdef
  set η := radCutoff (2 : ℝ) ρ R with hηdef
  rw [kOp_cutoff hw contDiff_radCutoff (differentiable_radCutoff) hXV]
  have hζ0 : 0 ≤ ζ X.1 := radCutoff_nonneg _
  have hζ1 : ζ X.1 ≤ 1 := radCutoff_le_one _
  have hη0 : 0 ≤ η X.2 := radCutoff_nonneg _
  have hη1 : η X.2 ≤ 1 := radCutoff_le_one _
  have hP := hMF X hXV
  have hwM := hM X hXV
  have hM0 : 0 ≤ M := (abs_nonneg _).trans hwM
  set δ := R - ρ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hδ1 : δ ≤ 1 := by rw [hδ]; linarith
  obtain ⟨ha, hb⟩ := hKc X.1 hXV.1
  set g := gN w X with hg
  have hg0 : 0 ≤ g := Real.sqrt_nonneg _
  have hcX : ∀ i, |cX w i X| ≤ g := fun i => abs_cX_le_gN w i X
  have hD1 : ∀ i, |fderiv ℝ ζ X.1 (EuclideanSpace.single i 1)| ≤ Cc / δ := fun i =>
    (abs_fderiv_single_le X.1 i).trans (hζ X.1).1
  have hD2 : ∀ i j, |fderiv ℝ (fderiv ℝ ζ) X.1 (EuclideanSpace.single j 1)
      (EuclideanSpace.single i 1)| ≤ Cc / δ ^ 2 := fun i j =>
    (abs_fderiv_fderiv_single_le X.1 i j).trans (hζ X.1).2
  have hCδ : 0 ≤ Cc / δ := by positivity
  -- the commutator
  have t1 : |deriv η X.2 * ζ X.1 * w X| ≤ Cc / δ * M := by
    rw [abs_mul, abs_mul, abs_of_nonneg hζ0]
    calc |deriv η X.2| * ζ X.1 * |w X| ≤ Cc / δ * 1 * M := by
          gcongr
          exact (abs_deriv_le_norm_fderiv X.2).trans (hη X.2)
      _ = Cc / δ * M := by ring
  have t2 : |∑ i, ∑ j, symmPart a X.1 i j *
      (fderiv ℝ (fderiv ℝ ζ) X.1 (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) *
          w X + fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * cX w j X +
        fderiv ℝ ζ X.1 (EuclideanSpace.single j 1) * cX w i X)| ≤
      N ^ 2 * (Kc * (Cc / δ ^ 2 * M + Cc / δ * g + Cc / δ * g)) := by
    refine abs_sum_sum_le_card_mul fun i j => ?_
    rw [abs_mul]
    refine mul_le_mul (abs_symmPart_le ha i j) ?_ (abs_nonneg _) hKc0
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul]; exact mul_le_mul (hD2 i j) hwM (abs_nonneg _) (by positivity)
    · rw [abs_mul]; exact mul_le_mul (hD1 i) (hcX j) (abs_nonneg _) hCδ
    · rw [abs_mul]; exact mul_le_mul (hD1 j) (hcX i) (abs_nonneg _) hCδ
  have t3 : |∑ i, b X.1 i * (fderiv ℝ ζ X.1 (EuclideanSpace.single i 1) * w X)| ≤
      N * (Kc * (Cc / δ * M)) := by
    refine abs_sum_le_card_mul fun i => ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul ((abs_apply_le_norm _ i).trans hb)
      (mul_le_mul (hD1 i) hwM (abs_nonneg _) hCδ) (by positivity) hKc0
  have hcomm : |cutComm a b ζ η w X| ≤ Cc / δ * M +
      (N ^ 2 * (Kc * (Cc / δ ^ 2 * M + Cc / δ * g + Cc / δ * g)) + N * (Kc * (Cc / δ * M))) := by
    rw [cutComm]
    refine (abs_add_le _ _).trans (add_le_add (by rw [abs_neg]; exact t1) ?_)
    rw [abs_mul, abs_of_nonneg hη0]
    calc η X.2 * |_| ≤ 1 * (N ^ 2 * (Kc * (Cc / δ ^ 2 * M + Cc / δ * g + Cc / δ * g)) +
          N * (Kc * (Cc / δ * M))) :=
        mul_le_mul hη1 ((abs_add_le _ _).trans (add_le_add t2 t3)) (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  -- the main terms
  have hmain : |-(η X.2 * ζ X.1) *
      parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ MF := by
    rw [abs_mul, abs_neg, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hζ0]
    calc η X.2 * ζ X.1 * |_| ≤ 1 * 1 * MF := by gcongr
      _ = MF := by ring
  have hlv : |lam * (η X.2 * (ζ X.1 * w X))| ≤ lam * M := by
    rw [abs_mul, abs_of_nonneg hlam, abs_mul, abs_mul, abs_of_nonneg hη0, abs_of_nonneg hζ0]
    calc lam * (η X.2 * (ζ X.1 * |w X|)) ≤ lam * (1 * (1 * M)) := by gcongr
      _ = lam * M := by ring
  have hδ2 : Cc / δ * M ≤ Cc / δ ^ 2 * M := by
    gcongr
    calc δ ^ 2 ≤ δ * 1 := by rw [sq]; gcongr
      _ = δ := mul_one δ
  have hNK : N * (Kc * (Cc / δ * M)) ≤ N * (Kc * (Cc / δ ^ 2 * M)) := by gcongr
  calc _ ≤ MF + (Cc / δ * M + (N ^ 2 * (Kc * (Cc / δ ^ 2 * M + Cc / δ * g + Cc / δ * g)) +
          N * (Kc * (Cc / δ * M)))) + lam * M :=
        (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hmain hcomm)) hlv)
    _ ≤ _ := by linear_combination hδ2 + hNK

end Bound

section Measurability

theorem continuous_eK : Continuous (eK : ℝ × (Fin N → ℝ) → E × ℝ) := by
  unfold eK
  fun_prop

theorem measurable_kL {g : E × ℝ → ℝ} (hg : Measurable g) : Measurable (kL g) :=
  Complex.measurable_ofReal.comp (hg.comp continuous_eK.measurable)

theorem aestronglyMeasurable_kL_of_continuousOn {g : E × ℝ → ℝ} (hΩo : IsOpen Ω)
    (hg : ContinuousOn g (Ω ×ˢ univ)) :
    AEStronglyMeasurable (kL g) (volume.restrict (parabolicCyl Ω ⊥)) := by
  have hmaps : MapsTo (eK : ℝ × (Fin N → ℝ) → E × ℝ) (parabolicCyl Ω ⊥) (Ω ×ˢ univ) :=
    fun z hz => ⟨hz.2, mem_univ _⟩
  have hc : ContinuousOn (fun z => (g (eK z) : ℂ)) (parabolicCyl Ω ⊥) :=
    Complex.continuous_ofReal.comp_continuousOn (hg.comp continuous_eK.continuousOn hmaps)
  exact hc.aestronglyMeasurable (IVP.isOpen_parabolicCyl_bot' hΩo).measurableSet

theorem continuousOn_gN {V : Set (E × ℝ)} {w : E × ℝ → ℝ} (hw : IsC21On V w) :
    ContinuousOn (gN w) V := by
  have hX : ∀ i, ContinuousOn (fun X => cX w i X) V := fun i =>
    (continuousOn_fderiv_slice hw).clm_apply continuousOn_const
  exact (continuousOn_finsetSum _ fun i _ => (hX i).pow 2).sqrt

theorem measurable_indicator_gN {V Q : Set (E × ℝ)} {w : E × ℝ → ℝ} (hw : IsC21On V w)
    (hQ : IsOpen Q) (hQV : Q ⊆ V) : Measurable (Q.indicator (gN w)) := by
  classical
  rw [← Set.piecewise_eq_indicator]
  exact ((continuousOn_gN hw).mono hQV).measurable_piecewise continuousOn_const
    hQ.measurableSet

theorem continuousOn_kOp_sub (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω)
    (hc : ContinuousOn c Ω) {v : E × ℝ → ℝ} (hv : IsC21On univ v) (lam : ℝ) :
    ContinuousOn (fun X => kOp a b c v X - lam * v X) (Ω ×ˢ univ) := by
  have hm : MapsTo (fun X : E × ℝ => X.1) (Ω ×ˢ univ) Ω := fun X hX => hX.1
  have ha' : ∀ i j, ContinuousOn (fun X : E × ℝ => symmPart a X.1 i j) (Ω ×ˢ univ) :=
    fun i j => (continuousOn_entry (continuousOn_symmPart ha) i j).comp continuousOn_fst hm
  have hb' : ∀ i, ContinuousOn (fun X : E × ℝ => b X.1 i) (Ω ×ˢ univ) := fun i =>
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hb.comp continuousOn_fst hm)
  have hc' : ContinuousOn (fun X : E × ℝ => c X.1) (Ω ×ˢ univ) := hc.comp continuousOn_fst hm
  have hvc : Continuous v := (IsC21On.contDiff_of_univ hv).continuous
  unfold kOp
  refine ContinuousOn.sub (ContinuousOn.add (ContinuousOn.add (ContinuousOn.add
    (continuous_cT hv).neg.continuousOn ?_) ?_) (hc'.mul hvc.continuousOn))
    (continuousOn_const.mul hvc.continuousOn)
  · exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (ha' i j).mul (continuous_cXX hv i j).continuousOn
  · exact continuousOn_finsetSum _ fun i _ => (hb' i).mul (continuous_cX hv i).continuousOn

end Measurability

section LpBound

variable {x₀ : E} {ρ R : ℝ} {w : E × ℝ → ℝ} {K : Set E}

theorem kL_add (f g : E × ℝ → ℝ) : kL (fun X => f X + g X) = kL f + kL g := by
  funext z; simp [kL]

theorem kL_const_mul (r : ℝ) (f : E × ℝ → ℝ) : kL (fun X => r * f X) = (r : ℂ) • kL f := by
  funext z; simp [kL]

theorem enorm_ofReal_of_nonneg {r : ℝ} (hr : 0 ≤ r) : ‖(r : ℂ)‖ₑ = ENNReal.ofReal r := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hr]

/-- **`L_p` bound** of `kOp v − λv` for the cut-off `v = η(t)ζ(x)w`, on Krylov's carrier. -/
theorem eLpNorm_kOp_cutV_le {q : ℝ≥0∞} (hq : 1 ≤ q) {M MF lam Kc Cc : ℝ} (hΩo : IsOpen Ω)
    (ha : ContinuousOn a Ω) (hb : ContinuousOn b Ω) (hc : ContinuousOn c Ω)
    (hρ : 0 ≤ ρ) (hρR : ρ < R) (hR1 : R ≤ 1)
    (hball : closedBall x₀ R ⊆ K) (hKΩ : K ⊆ Ω) (hw : IsC21On (Ω ×ˢ Ioo (0 : ℝ) 4) w)
    (hM0 : 0 ≤ M) (hM : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4, |w X| ≤ M) (hMF0 : 0 ≤ MF)
    (hMF : ∀ X ∈ Ω ×ˢ Ioo (0 : ℝ) 4,
      |parabolicOp (fun X => a X.1) (fun X => b X.1) (fun X => c X.1) w X| ≤ MF)
    (hlam : 0 ≤ lam) (hKc0 : 0 ≤ Kc) (hKc : ∀ x ∈ Ω, (∀ i j, |a x i j| ≤ Kc) ∧ ‖b x‖ ≤ Kc)
    (hCc0 : 0 ≤ Cc) (hζ : ∀ y : E, ‖fderiv ℝ (radCutoff x₀ ρ R) y‖ ≤ Cc / (R - ρ) ∧
      ‖fderiv ℝ (fderiv ℝ (radCutoff x₀ ρ R)) y‖ ≤ Cc / (R - ρ) ^ 2)
    (hη : ∀ t : ℝ, ‖fderiv ℝ (radCutoff (2 : ℝ) ρ R) t‖ ≤ Cc / (R - ρ))
    {S : Set (E × ℝ)} (hS : MeasurableSet S) (hRS : stCyl x₀ R ⊆ S) :
    eLpNorm (kL (fun X => kOp a b c (cutV x₀ ρ R w) X - lam * cutV x₀ ρ R w X)) q
        (volume.restrict (parabolicCyl Ω ⊥)) ≤
      ENNReal.ofReal (MF + lam * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / (R - ρ) ^ 2) *
          eLpNorm (kL (S.indicator 1)) q (volume.restrict (parabolicCyl Ω ⊥)) +
        ENNReal.ofReal (2 * N ^ 2 * Kc * Cc / (R - ρ)) *
          eLpNorm (kL ((stCyl x₀ R).indicator (gN w))) q
            (volume.restrict (parabolicCyl Ω ⊥)) := by
  have hδ0 : 0 < R - ρ := by linarith
  set α₁ := MF + lam * M + Cc * (1 + N ^ 2 * Kc + N * Kc) * M / (R - ρ) ^ 2 with hα₁
  set α₂ := 2 * N ^ 2 * Kc * Cc / (R - ρ) with hα₂
  have hα₁0 : 0 ≤ α₁ := by positivity
  have hα₂0 : 0 ≤ α₂ := by positivity
  have hv := isC21On_cutV (x₀ := x₀) hw hρ hρR (fun X hX => mem_window_of_mem_stCyl hR1 hball
    hKΩ hX)
  have hmeas := aestronglyMeasurable_kL_of_continuousOn hΩo (continuousOn_kOp_sub ha hb hc hv lam)
  have hm1 : AEStronglyMeasurable (kL (S.indicator 1)) (volume.restrict (parabolicCyl Ω ⊥)) :=
    (measurable_kL (measurable_const.indicator hS)).aestronglyMeasurable
  have hm2 : AEStronglyMeasurable (kL ((stCyl x₀ R).indicator (gN w)))
      (volume.restrict (parabolicCyl Ω ⊥)) :=
    (measurable_kL (measurable_indicator_gN hw (isOpen_stCyl x₀ R)
      (fun X hX => mem_window_of_mem_stCyl hR1 hball hKΩ hX))).aestronglyMeasurable
  refine (eLpNorm_mono (g := kL (fun X => α₁ * S.indicator 1 X +
    α₂ * (stCyl x₀ R).indicator (gN w) X)) hmeas fun z => ?_).trans ?_
  · rw [norm_kL, norm_kL]
    refine (abs_kOp_cutV_le hρ hρR hR1 hball hKΩ hw hM hMF hlam hKc0 hKc hCc0 hζ hη _).trans
      (le_trans ?_ (le_abs_self _))
    gcongr
    exact zero_le_one
  · rw [kL_add, kL_const_mul, kL_const_mul]
    refine (eLpNorm_add_le hq).trans ?_
    rw [eLpNorm_const_smul, eLpNorm_const_smul, enorm_ofReal_of_nonneg hα₁0,
      enorm_ofReal_of_nonneg hα₂0]

/-- Where the cut-off is identically `1`, the spatial derivatives of `v` are those of `w`. -/
theorem cX_cutV_eq {V : Set (E × ℝ)} (hw : IsC21On V w) (hρ : 0 ≤ ρ) (hρR : ρ < R)
    {X : E × ℝ} (hX : X ∈ stCyl x₀ ρ) (hXV : X ∈ V) (i : Fin N) :
    cX (cutV x₀ ρ R w) i X = cX w i X := by
  have hζ1 := radCutoff_eventuallyEq_one (y₀ := x₀) (R := R) hρ hρR hX.1
  have hX2 : X.2 ∈ ball (2 : ℝ) ρ := by rw [Real.ball_eq_Ioo]; exact hX.2
  have hη1 := (radCutoff_eventuallyEq_one (y₀ := (2 : ℝ)) (R := R) hρ hρR hX2).self_of_nhds
  have hD : fderiv ℝ (radCutoff x₀ ρ R) X.1 = 0 := by
    rw [hζ1.fderiv_eq]; exact fderiv_const_apply _
  unfold cutV
  rw [cX_time_mul, cX_space_mul hw (differentiable_radCutoff) hXV, hD,
    hζ1.self_of_nhds, hη1]
  simp

/-- Where the cut-off is identically `1`, the gradient of `v` is that of `w`. -/
theorem indicator_gN_le_gN_cutV {V : Set (E × ℝ)} (hw : IsC21On V w) (hρ : 0 ≤ ρ)
    (hρR : ρ < R) (hsub : stCyl x₀ ρ ⊆ V) (X : E × ℝ) :
    (stCyl x₀ ρ).indicator (gN w) X ≤ gN (cutV x₀ ρ R w) X := by
  by_cases hX : X ∈ stCyl x₀ ρ
  · rw [indicator_of_mem hX]
    have e : ∀ i, cX (cutV x₀ ρ R w) i X = cX w i X := fun i =>
      cX_cutV_eq hw hρ hρR hX (hsub hX) i
    simp only [gN, e, le_refl]
  · rw [indicator_of_notMem hX]
    exact Real.sqrt_nonneg _

end LpBound

end ReactionDiffusionLib.LamLou.Internal.Ch01Lim

end
