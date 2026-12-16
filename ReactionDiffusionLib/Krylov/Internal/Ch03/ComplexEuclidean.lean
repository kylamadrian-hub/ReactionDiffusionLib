/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexFeffermanStein
public import ReactionDiffusionLib.Krylov.Internal.Ch03.EllipticHardyLittlewood

/-!
# Krylov, §3.3 for complex-valued functions: Theorems 3.3.1, 3.3.2 and Corollary 3.3.3

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96, Ch. 3,
§3, pp. 87–91; `𝓛_p` consists of complex-valued functions (p. xv).

* `cylMaximalV`, `cylSharpV`, `ballMaximalV`, `ballSharpV`: `𝕄g`, `g^♯` (§3.3, (1)) and their
  elliptic counterparts for `E`-valued functions; for `E = ℝ` they are definitionally
  `cylMaximalR`, `cylSharpR`, `ballMaximalR`, `ballSharpR`.
* Pointwise bounds `g^# ≤ N g^♯` and `g^♯ ≤ 2𝕄g` for `E`-valued `g` (same proofs as for real
  `g`).
* `thm_3_3_1_complex`, `thm_3_3_1_elliptic_complex`, `thm_3_3_1_full_complex`,
  `thm_3_3_2_normed`, `thm_3_3_2_elliptic_normed`, `thm_3_3_2_full_complex`,
  `cor_3_3_3_complex`, `cor_3_3_3_elliptic_complex`, `cor_3_3_3_full_complex`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Krylov, §3.3, (1) (p. 87)** for `E`-valued `g`:
`𝕄g(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y)| dyds`. -/
noncomputable def cylMaximalV (g : ℝ × (Fin d → ℝ) → E) (z : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ)) (_ : z ∈ parabolicCylinderL2 r c),
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ

/-- **Krylov, §3.3, (1) (p. 87)** for `E`-valued `g`:
`g^♯(t,x) = sup_{Q∈ℚ:(t,x)∈Q} ⨍_Q |g(s,y) − g_Q| dyds`. -/
noncomputable def cylSharpV (g : ℝ × (Fin d → ℝ) → E) (z : ℝ × (Fin d → ℝ)) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : ℝ × (Fin d → ℝ)) (_ : z ∈ parabolicCylinderL2 r c),
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w - ⨍ v in parabolicCylinderL2 r c, g v‖ₑ

/-- **Krylov, §3.3 (p. 87)** for `E`-valued `f`: `𝕄f(x) = sup_{B∈𝔹:x∈B} ⨍_B |f(y)| dy`. -/
noncomputable def ballMaximalV (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBallL2 c r), ⨍⁻ y in euclBallL2 c r, ‖f y‖ₑ

/-- **Krylov, §3.3 (p. 87)** for `E`-valued `f`: `f^♯(x) = sup_{B∈𝔹:x∈B} ⨍_B |f(y) − f_B| dy`. -/
noncomputable def ballSharpV (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r) (c : Fin d → ℝ) (_ : x ∈ euclBallL2 c r),
    ⨍⁻ y in euclBallL2 c r, ‖f y - ⨍ v in euclBallL2 c r, f v‖ₑ

theorem cylMaximalV_real (g : ℝ × (Fin d → ℝ) → ℝ) : cylMaximalV g = cylMaximalR g := rfl

theorem cylSharpV_real (g : ℝ × (Fin d → ℝ) → ℝ) : cylSharpV g = cylSharpR g := rfl

theorem ballMaximalV_real (f : (Fin d → ℝ) → ℝ) : ballMaximalV f = ballMaximalR f := rfl

theorem ballSharpV_real (f : (Fin d → ℝ) → ℝ) : ballSharpV f = ballSharpR f := rfl

omit [NormedSpace ℝ E] in
theorem cylMaximalV_eq_cylMaximal_norm (g : ℝ × (Fin d → ℝ) → E) :
    cylMaximalV g = cylMaximalR (fun z => ‖g z‖) := by
  funext z
  simp only [cylMaximalV, cylMaximalR, eNorm_norm]

omit [NormedSpace ℝ E] in
theorem ballMaximalV_eq_ballMaximal_norm (f : (Fin d → ℝ) → E) :
    ballMaximalV f = ballMaximalR (fun x => ‖f x‖) := by
  funext x
  simp only [ballMaximalV, ballMaximalR, eNorm_norm]

omit [NormedSpace ℝ E] in
theorem measurable_cylMaximalV (g : ℝ × (Fin d → ℝ) → E) : Measurable (cylMaximalV g) :=
  measurable_iSup_cyl _

theorem measurable_cylSharpV (g : ℝ × (Fin d → ℝ) → E) : Measurable (cylSharpV g) :=
  measurable_iSup_cyl _

omit [NormedSpace ℝ E] in
theorem measurable_ballMaximalV (f : (Fin d → ℝ) → E) : Measurable (ballMaximalV f) :=
  measurable_iSup_ball _

theorem measurable_ballSharpV (f : (Fin d → ℝ) → E) : Measurable (ballSharpV f) :=
  measurable_iSup_ball _

omit [NormedSpace ℝ E] in
theorem setLAverage_le_cylMaximalV (g : ℝ × (Fin d → ℝ) → E) {r : ℝ} (hr : 0 < r)
    {c z : ℝ × (Fin d → ℝ)} (hz : z ∈ parabolicCylinderL2 r c) :
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ ≤ cylMaximalV g z :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : z ∈ parabolicCylinderL2 r c) =>
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w‖ₑ) c hz le_rfl)

theorem setLAverage_le_cylSharpV (g : ℝ × (Fin d → ℝ) → E) {r : ℝ} (hr : 0 < r)
    {c z : ℝ × (Fin d → ℝ)} (hz : z ∈ parabolicCylinderL2 r c) :
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w - ⨍ v in parabolicCylinderL2 r c, g v‖ₑ ≤
      cylSharpV g z :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : z ∈ parabolicCylinderL2 r c) =>
    ⨍⁻ w in parabolicCylinderL2 r c, ‖g w - ⨍ v in parabolicCylinderL2 r c, g v‖ₑ) c hz le_rfl)

omit [NormedSpace ℝ E] in
theorem setLAverage_le_ballMaximalV (f : (Fin d → ℝ) → E) {r : ℝ} (hr : 0 < r)
    {c x : Fin d → ℝ} (hx : x ∈ euclBallL2 c r) :
    ⨍⁻ y in euclBallL2 c r, ‖f y‖ₑ ≤ ballMaximalV f x :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : x ∈ euclBallL2 c r) =>
    ⨍⁻ y in euclBallL2 c r, ‖f y‖ₑ) c hx le_rfl)

theorem setLAverage_le_ballSharpV (f : (Fin d → ℝ) → E) {r : ℝ} (hr : 0 < r)
    {c x : Fin d → ℝ} (hx : x ∈ euclBallL2 c r) :
    ⨍⁻ y in euclBallL2 c r, ‖f y - ⨍ v in euclBallL2 c r, f v‖ₑ ≤ ballSharpV f x :=
  le_iSup₂_of_le r hr (le_iSup₂_of_le (f := fun c (_ : x ∈ euclBallL2 c r) =>
    ⨍⁻ y in euclBallL2 c r, ‖f y - ⨍ v in euclBallL2 c r, f v‖ₑ) c hx le_rfl)

/-- **Krylov, Exercise* 3.2.5 (consequence)** for `E`-valued `f`: for any constant `c`,
`⨍_C |f − f_C| ≤ 2 ⨍_C |f − c|`. -/
theorem setLAverage_sub_setAverage_le_V [CompleteSpace E] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {s : Set Ω} (hs0 : μ s ≠ 0) (hs : μ s ≠ ∞) {f : Ω → E}
    (hf : IntegrableOn f s μ) (c : E) :
    ⨍⁻ y in s, ‖f y - ⨍ v in s, f v ∂μ‖ₑ ∂μ ≤ 2 * ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
  have hconst : ‖(⨍ v in s, f v ∂μ) - c‖ₑ ≤ ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ := by
    have hsub : ⨍ v in s, (f v - c) ∂μ = (⨍ v in s, f v ∂μ) - c := by
      rw [setAverage_fun_sub hf (integrableOn_const hs), setAverage_const hs0 hs]
    rw [← hsub]
    exact eNorm_setAverage_le_setLAverage μ s _
  calc ⨍⁻ y in s, ‖f y - ⨍ v in s, f v ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ y in s, (‖f y - c‖ₑ + ‖(⨍ v in s, f v ∂μ) - c‖ₑ) ∂μ := by
        simp only [setLAverage_eq]
        gcongr with y
        calc ‖f y - ⨍ v in s, f v ∂μ‖ₑ = ‖(f y - c) - ((⨍ v in s, f v ∂μ) - c)‖ₑ := by
              rw [sub_sub_sub_cancel_right]
          _ ≤ _ := eNorm_sub_le
    _ = ⨍⁻ y in s, ‖f y - c‖ₑ ∂μ + ‖(⨍ v in s, f v ∂μ) - c‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
          ENNReal.mul_div_cancel_right hs0 hs]
    _ ≤ _ := by rw [two_mul]; gcongr

/-- `⨍_Q |g − g_Q| ≤ 2 ⨍_Q |g|` for `E`-valued `g`. -/
theorem setLAverage_sub_le_two_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Q : Set Ω}
    (hQ0 : μ Q ≠ 0) (hQtop : μ Q ≠ ∞) (g : Ω → E) :
    ⨍⁻ w in Q, ‖g w - ⨍ v in Q, g v ∂μ‖ₑ ∂μ ≤ 2 * ⨍⁻ w in Q, ‖g w‖ₑ ∂μ := by
  calc ⨍⁻ w in Q, ‖g w - ⨍ v in Q, g v ∂μ‖ₑ ∂μ
      ≤ ⨍⁻ w in Q, (‖g w‖ₑ + ‖⨍ v in Q, g v ∂μ‖ₑ) ∂μ := by
        simp only [setLAverage_eq]
        gcongr with w
        exact eNorm_sub_le
    _ = (⨍⁻ w in Q, ‖g w‖ₑ ∂μ) + ‖⨍ v in Q, g v ∂μ‖ₑ := by
        simp only [setLAverage_eq]
        rw [lintegral_add_right _ measurable_const, setLIntegral_const, ENNReal.add_div,
          ENNReal.mul_div_cancel_right hQ0 hQtop]
    _ ≤ (⨍⁻ w in Q, ‖g w‖ₑ ∂μ) + ⨍⁻ w in Q, ‖g w‖ₑ ∂μ := by
        gcongr
        exact eNorm_setAverage_le_setLAverage μ Q g
    _ = _ := by rw [← two_mul]

/-- `g^♯ ≤ 2𝕄g` (Krylov, p. 91) for `E`-valued `g`. -/
theorem cylSharpV_le_two_mul_cylMaximalV (g : ℝ × (Fin d → ℝ) → E) (z : ℝ × (Fin d → ℝ)) :
    cylSharpV g z ≤ 2 * cylMaximalV g z := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hz => ?_
  refine (setLAverage_sub_le_two_mul (volume_parabolicCylinder_ne_zero c hr)
    (volume_parabolicCylinder_ne_top c hr) g).trans ?_
  gcongr
  exact setLAverage_le_cylMaximalV g hr hz

/-- `f^♯ ≤ 2𝕄f` (Krylov, p. 91) for `E`-valued `f`. -/
theorem ballSharpV_le_two_mul_ballMaximalV (f : (Fin d → ℝ) → E) (x : Fin d → ℝ) :
    ballSharpV f x ≤ 2 * ballMaximalV f x := by
  refine iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun hx => ?_
  refine (setLAverage_sub_le_two_mul (volume_euclBall_ne_zero c hr)
    (volume_euclBall_ne_top c hr) f).trans ?_
  gcongr
  exact setLAverage_le_ballMaximalV f hr hx

/-- On `ℝ^0` (a point) every `f^♯` vanishes (`E`-valued `f`). -/
theorem ballSharpV_of_eq_zero [CompleteSpace E] (hd : d = 0) (f : (Fin d → ℝ) → E) :
    ballSharpV f = 0 := by
  subst hd
  funext x
  refine le_antisymm (iSup_le fun r => iSup_le fun hr => iSup_le fun c => iSup_le fun _ => ?_)
    zero_le
  have hcst : ∀ y, f y - ⨍ v in euclBallL2 c r, f v = 0 := fun y => by
    rw [show (fun v => f v) = fun _ => f y from funext fun v => congrArg f (Subsingleton.elim v y),
      setAverage_const (volume_euclBall_ne_zero c hr) (volume_euclBall_ne_top c hr), sub_self]
  simp [hcst]

/-- The pointwise inequality `g^# ≤ N g^♯` (parabolic dyadic cubes and cylinders), Krylov's proof
of Theorem 3.3.1, for `E`-valued `g`. -/
theorem dyadicSharpV_le_cylSharpV [CompleteSpace E] {g : ℝ × (Fin d → ℝ) → E}
    (hg : LocallyIntegrable g volume) (z : ℝ × (Fin d → ℝ)) :
    dyadicSharpV volume (parabolicDyadicPartition d) g z ≤
      (2 * (ENNReal.ofReal (((d : ℝ) + 2) ^ (d + 2)) * unitBallVolume d)) * cylSharpV g z := by
  have hF := isFiltrationOfPartitions_parabolicDyadic d
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 2) ^ (d + 2)) * unitBallVolume d
  refine iSup_le fun n => ?_
  rw [partCell_parabolicDyadic]
  set i := pdIndex n z
  set C := parabolicDyadicCube d n i
  have hCQ := parabolicDyadicCube_subset_cylinder n i
  have hzC : z ∈ C := mem_parabolicDyadicCube_pdIndex n z
  have hC0 : volume C ≠ 0 := by
    rw [volume_parabolicDyadicCube]; exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hCtop : volume C ≠ ∞ := by rw [volume_parabolicDyadicCube]; exact ENNReal.ofReal_ne_top
  have hr : 0 < ((d : ℝ) + 2) * (2 : ℝ) ^ (-n) := by positivity
  have hQtop := volume_parabolicCylinder_ne_top (cubeCylCenter n i) hr
  have hCm : MeasurableSet C := hF.measurableSet n C ⟨i, rfl⟩
  have hsub : C ⊆ Icc ((i.1 : ℝ) * (4 : ℝ) ^ (-n)) (((i.1 : ℝ) + 1) * (4 : ℝ) ^ (-n)) ×ˢ
      Set.pi univ fun k =>
        Icc ((i.2 k : ℝ) * (2 : ℝ) ^ (-n)) (((i.2 k : ℝ) + 1) * (2 : ℝ) ^ (-n)) :=
    prod_mono Ico_subset_Icc_self (pi_mono fun k _ => Ico_subset_Icc_self)
  have hCint : IntegrableOn g C volume :=
    (hg.integrableOn_isCompact (isCompact_Icc.prod
      (isCompact_univ_pi fun k => isCompact_Icc))).mono_set hsub
  have hcongr : ⨍⁻ y in C, ‖g y - condAvgV volume (parabolicDyadicPartition d) g n y‖ₑ =
      ⨍⁻ y in C, ‖g y - ⨍ v in C, g v‖ₑ := by
    simp only [setLAverage_eq]
    congr 1
    refine setLIntegral_congr_fun hCm fun y hy => ?_
    rw [condAvgV, partCell_parabolicDyadic, mem_parabolicDyadicCube_iff.1 hy]
  rw [hcongr]
  set Q := parabolicCylinderL2 (((d : ℝ) + 2) * (2 : ℝ) ^ (-n)) (cubeCylCenter n i)
  calc ⨍⁻ y in C, ‖g y - ⨍ v in C, g v‖ₑ
      ≤ 2 * ⨍⁻ y in C, ‖g y - ⨍ v in Q, g v‖ₑ :=
        setLAverage_sub_setAverage_le_V hC0 hCtop hCint _
    _ ≤ 2 * (N₁ * ⨍⁻ y in Q, ‖g y - ⨍ v in Q, g v‖ₑ) := by
        gcongr
        exact setLAverage_le_mul_of_subset hCQ (volume_cubeCylinder n i) hC0 hCtop hQtop _
    _ ≤ 2 * (N₁ * cylSharpV g z) := by
        gcongr
        exact setLAverage_le_cylSharpV g hr (hCQ hzC)
    _ = _ := by ring

/-- The pointwise inequality `f^# ≤ N f^♯` (dyadic cubes and balls in `ℝ^d`) for `E`-valued
`f`. -/
theorem dyadicSharpV_le_ballSharpV [CompleteSpace E] {f : (Fin d → ℝ) → E}
    (hf : LocallyIntegrable f volume) (x : Fin d → ℝ) :
    dyadicSharpV volume (dyadicPartition d) f x ≤
      (2 * (ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d)) * ballSharpV f x := by
  set N₁ : ℝ≥0∞ := ENNReal.ofReal (((d : ℝ) + 1) ^ d) * unitBallVolume d
  refine iSup_le fun n => ?_
  rw [partCell_dyadic]
  set i := dIndex n x
  set C := dyadicCube d n i
  set r := ((d : ℝ) + 1) * (2 : ℝ) ^ (-n)
  set B := euclBallL2 (cubeBallCenter n i) r
  have hCB : C ⊆ B := dyadicCube_subset_ball n i
  have hxC : x ∈ C := mem_dyadicCube_dIndex n x
  have hr : 0 < r := by positivity
  have hBtop := volume_euclBall_ne_top (cubeBallCenter n i) hr
  have hCm : MeasurableSet C := MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hsub : C ⊆ Set.pi univ fun k =>
      Icc ((i k : ℝ) * (2 : ℝ) ^ (-n)) (((i k : ℝ) + 1) * (2 : ℝ) ^ (-n)) :=
    pi_mono fun k _ => Ico_subset_Icc_self
  have hCint : IntegrableOn f C volume :=
    (hf.integrableOn_isCompact (isCompact_univ_pi fun k => isCompact_Icc)).mono_set hsub
  have hcongr : ⨍⁻ y in C, ‖f y - condAvgV volume (dyadicPartition d) f n y‖ₑ =
      ⨍⁻ y in C, ‖f y - ⨍ v in C, f v‖ₑ := by
    simp only [setLAverage_eq]
    congr 1
    refine setLIntegral_congr_fun hCm fun y hy => ?_
    rw [condAvgV, partCell_dyadic, mem_dyadicCube_iff.1 hy]
  rw [hcongr]
  calc ⨍⁻ y in C, ‖f y - ⨍ v in C, f v‖ₑ
      ≤ 2 * ⨍⁻ y in C, ‖f y - ⨍ v in B, f v‖ₑ :=
        setLAverage_sub_setAverage_le_V (volume_dyadicCube_ne_zero n i)
          (volume_dyadicCube_ne_top n i) hCint _
    _ ≤ 2 * (N₁ * ⨍⁻ y in B, ‖f y - ⨍ v in B, f v‖ₑ) := by
        gcongr
        exact setLAverage_le_mul_of_subset hCB (volume_cubeBall n i)
          (volume_dyadicCube_ne_zero n i) (volume_dyadicCube_ne_top n i) hBtop _
    _ ≤ 2 * (N₁ * ballSharpV f x) := by
        gcongr
        exact setLAverage_le_ballSharpV f hr (hCB hxC)
    _ = _ := by ring

end ReactionDiffusionLib.Krylov

end
