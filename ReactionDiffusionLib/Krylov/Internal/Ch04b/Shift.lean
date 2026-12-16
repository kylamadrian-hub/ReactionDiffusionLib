/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04.Thm4_3_1
public import ReactionDiffusionLib.Krylov.Internal.Ch02.Thm2_1_6Transl
public import ReactionDiffusionLib.Krylov.Internal.Ch03.ComplexEuclideanThms
public import ReactionDiffusionLib.Krylov.Internal.Ch02.W12pUnique

/-!
# Theorem 4.3.1 on the translated cylinders `Q_r(t, x)`

Krylov, GSM 96, proof of Theorem 4.3.7 (p. 108): "applying (1) to the translates of `Q_r`, we
get for any `Q ∈ ℚ` [...]". Here `Q = Q_r(c) = (c_t, c_t + r²) × B_r(c_x)` is
`parabolicCylinderL2 r c` of Chapter 3 and `Q' = Q_{νr}(c)`. For `u ∈ C_0^∞` the estimate (1) of
Theorem 4.3.1 is applied to `u(· + c)` and to the coefficients `a(· + c_t)`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

theorem mem_parabolicCylinder_iff_sub {r : ℝ} {c w : ℝ × (Fin d → ℝ)} :
    w ∈ parabolicCylinderL2 r c ↔ w - c ∈ cylQ d r := by
  have hb : ‖WithLp.toLp 2 (w.2 - c.2)‖ = Real.sqrt (∑ i, (w - c).2 i ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs]
  simp only [parabolicCylinderL2, cylQ, mem_prod, mem_Ioo, euclBallL2, eBall, mem_ofPred_eq,
    Prod.fst_sub, hb]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨by linarith, by linarith⟩, h3⟩

theorem preimage_add_parabolicCylinder (r : ℝ) (c : ℝ × (Fin d → ℝ)) :
    (fun w => w + c) ⁻¹' parabolicCylinderL2 r c = cylQ d r := by
  ext w
  simp [mem_parabolicCylinder_iff_sub]

/-- Averages over `Q_ρ` of translates are averages over `Q_ρ(c)`. -/
theorem setAverage_cylQ_comp_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ × (Fin d → ℝ) → E) (ρ : ℝ) (c : ℝ × (Fin d → ℝ)) :
    ⨍ w in cylQ d ρ, g (w + c) = ⨍ w in parabolicCylinderL2 ρ c, g w := by
  have : (volume : Measure (ℝ × (Fin d → ℝ))).IsAddRightInvariant :=
    volume_isAddRightInvariant_prod d
  have hmp := measurePreserving_add_right (volume : Measure (ℝ × (Fin d → ℝ))) c
  have hme := (MeasurableEquiv.addRight c).measurableEmbedding
  have hI := hmp.setIntegral_preimage_emb hme g (parabolicCylinderL2 ρ c)
  have hV : volume.real ((fun w => w + c) ⁻¹' parabolicCylinderL2 ρ c) =
      volume.real (parabolicCylinderL2 ρ c) := by
    simp only [Measure.real]
    rw [hmp.measure_preimage (measurableSet_parabolicCylinder ρ c).nullMeasurableSet]
  rw [preimage_add_parabolicCylinder] at hI hV
  rw [setAverage_eq, setAverage_eq, hI, hV]

theorem isCh4Coeff_shift {κ : ℝ} {a : ℝ → Matrix (Fin d) (Fin d) ℝ} (ha : IsCh4Coeff κ a)
    (s : ℝ) : IsCh4Coeff κ fun t => a (t + s) :=
  ⟨fun i j => (ha.1 i j).comp_quasiMeasurePreserving
    (measurePreserving_add_right volume s).quasiMeasurePreserving,
    fun t i j => ha.2.1 (t + s) i j, fun t ξ => ha.2.2 (t + s) ξ⟩

theorem dXc_translate (u : ℝ × (Fin d → ℝ) → ℂ) (c : ℝ × (Fin d → ℝ)) (i : Fin d) :
    dXcF (fun z => u (z + c)) i = fun z => dXcF u i (z + c) := by
  funext z
  simp only [dXcF]
  rw [fderiv_comp_add_right]

theorem dXXc_translate (u : ℝ × (Fin d → ℝ) → ℂ) (c : ℝ × (Fin d → ℝ)) :
    dXXcF (fun z => u (z + c)) = fun i j z => dXXcF u i j (z + c) := by
  funext i j z
  simp only [dXXcF, dXc_translate]
  rw [fderiv_comp_add_right]

theorem dTc_translate (u : ℝ × (Fin d → ℝ) → ℂ) (c : ℝ × (Fin d → ℝ)) :
    dTcF (fun z => u (z + c)) = fun z => dTcF u (z + c) := by
  funext z
  simp only [dTcF]
  rw [fderiv_comp_add_right]

theorem heatF_translate (a : ℝ → Matrix (Fin d) (Fin d) ℝ) (u : ℝ × (Fin d → ℝ) → ℂ)
    (c : ℝ × (Fin d → ℝ)) :
    heatF (fun t => a (t + c.1)) (fun z => u (z + c)) = fun z => heatF a u (z + c) := by
  funext z
  simp only [heatF, modelOp, dXXc_translate, dTc_translate, Prod.fst_add]

/-- **Theorem 4.3.1 on `Q_r(c)`** for `u ∈ C_0^∞`: there is `C = C(d, κ)` with
`⨍_{Q_r(c)} |u_xx − (u_xx)_{Q_r(c)}|² ≤ C ν^{d+2} ⨍_{Q_{νr}(c)} |Lu + u_t|²
  + C ν^{-2} ⨍_{Q_{νr}(c)} |u_xx|²`. -/
theorem osc_parabolicCylinder_le {κ : ℝ} (hκ : 0 < κ ∧ κ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ → Matrix (Fin d) (Fin d) ℝ, IsCh4Coeff κ a →
      ∀ ν r : ℝ, 4 ≤ ν → 0 < r → ∀ u : ℝ × (Fin d → ℝ) → ℂ, IsTestC u →
      ∀ c : ℝ × (Fin d → ℝ),
      ⨍ w in parabolicCylinderL2 r c, hessNorm (fun i j w => dXXcF u i j w -
          ⨍ v in parabolicCylinderL2 r c, dXXcF u i j v) w ^ 2 ≤
        C * ν ^ (d + 2) * (⨍ w in parabolicCylinderL2 (ν * r) c, ‖heatF a u w‖ ^ 2) +
          C * (ν ^ 2)⁻¹ * ⨍ w in parabolicCylinderL2 (ν * r) c, hessNorm (dXXcF u) w ^ 2 := by
  obtain ⟨C, hC0, hC⟩ := thm_4_3_1_test (d := d) hκ
  refine ⟨C, hC0, fun a ha ν r hν hr u hu c => ?_⟩
  have h := hC _ (isCh4Coeff_shift ha c.1) ν r hν hr _ (hu.translate c)
  simp only [oscQ, avgN, avgH, dXXc_translate, heatF_translate] at h
  have hm : ∀ i j, ⨍ v in cylQ d r, dXXcF u i j (v + c) =
      ⨍ v in parabolicCylinderL2 r c, dXXcF u i j v := fun i j =>
    setAverage_cylQ_comp_add (dXXcF u i j) r c
  simp only [hm] at h
  have e1 := setAverage_cylQ_comp_add (fun w => hessNorm (fun i j w => dXXcF u i j w -
      ⨍ v in parabolicCylinderL2 r c, dXXcF u i j v) w ^ 2) r c
  have e2 := setAverage_cylQ_comp_add (fun w => ‖heatF a u w‖ ^ 2) (ν * r) c
  have e3 := setAverage_cylQ_comp_add (fun w => hessNorm (dXXcF u) w ^ 2) (ν * r) c
  beta_reduce at e1 e2 e3
  rw [← e1, ← e2, ← e3]
  exact h

end ReactionDiffusionLib.Krylov.Ch04b

end
