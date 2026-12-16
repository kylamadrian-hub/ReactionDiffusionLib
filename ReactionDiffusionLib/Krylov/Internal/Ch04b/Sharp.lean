/-
Copyright (c) 2026 Adrian Lam. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Adrian Lam
-/
module

public import ReactionDiffusionLib.Krylov.Internal.Ch04b.Shift

/-!
# Krylov, Theorem 4.3.7 (p. 107): the estimate of `u_xx` for `p > 2`

N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Sobolev Spaces*, GSM 96,
proof of Theorem 4.3.7 (p. 108): "It follows that for any `(t,x) ∈ ℝ^{d+1}` and `Q ∈ ℚ` such
that `Q ∋ (t,x)` it holds that `|u_xx − (u_xx)_Q|_Q ≤ N ν^{(d+2)/2} 𝕄^{1/2}(f²)(t,x)
+ N ν^{-1} 𝕄^{1/2}(|u_xx|²)(t,x)`, that is, `(u_xx)^♯ ≤ N ν^{(d+2)/2} 𝕄^{1/2}(f²)
+ N ν^{-1} 𝕄^{1/2}(|u_xx|²)` (5) on `ℝ^{d+1}`. By the Hardy–Littlewood theorem (Theorem 3.3.2)
and the fact that `p/2 > 1` [...] the Fefferman–Stein theorem (see Theorems 3.2.10 and 3.3.1)
allow us to conclude [...] By taking `ν` such that `N_1 ν^{-1} < 1/2`, we finish proving (4) in
what concerns `u_xx`."

Here for `u ∈ C_0^∞(ℝ^{d+1})` and `f = Lu + u_t` (`heatF a u`); the sharp function is taken
entrywise (`cylSharpV (u_{x^i x^j})`), and (5) is used in the squared form
`((u_{x^ix^j})^♯)² ≤ A 𝕄(|f|²) + B 𝕄(|u_xx|²)`, `A = C ν^{d+2}`, `B = C ν^{-2}`.
-/

@[expose] public section

namespace ReactionDiffusionLib.Krylov.Ch04b

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {d : ℕ}

/-- `(⨍_s H)² ≤ ⨍_s H²`. -/
theorem sq_setAverage_le {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    (hs0 : μ s ≠ 0) (hst : μ s ≠ ∞) {H : X → ℝ} (h1 : IntegrableOn H s μ)
    (h2 : IntegrableOn (fun x => H x ^ 2) s μ) :
    (⨍ x in s, H x ∂μ) ^ 2 ≤ ⨍ x in s, H x ^ 2 ∂μ := by
  have : IsFiniteMeasure (μ.restrict s) := isFiniteMeasure_restrict.2 hst
  set V := μ.real s
  have hV : 0 < V := ENNReal.toReal_pos hs0 hst
  set m := ⨍ x in s, H x ∂μ
  have hm : ∫ x in s, H x ∂μ = V * m := by
    simp only [m, setAverage_eq, smul_eq_mul, V]
    rw [mul_inv_cancel_left₀ hV.ne']
  have h0 : 0 ≤ ∫ x in s, (H x - m) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have e : (fun x => (H x - m) ^ 2) = fun x => (H x ^ 2 - (2 * m) * H x) + m ^ 2 := by
    funext x; ring
  have hi : Integrable (fun x => H x ^ 2 - 2 * m * H x) (μ.restrict s) :=
    h2.sub (h1.const_mul (2 * m))
  rw [e, integral_add hi (integrable_const _),
    integral_sub h2 (h1.const_mul _), integral_const_mul, hm, integral_const] at h0
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul] at h0
  rw [setAverage_eq, smul_eq_mul, le_inv_mul_iff₀ hV]
  change 0 ≤ _ - _ * (V * m) + V * m ^ 2 at h0
  nlinarith

theorem ofReal_sq_le (x : ℝ) : ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2) := by
  rcases le_or_gt 0 x with hx | hx
  · rw [ENNReal.ofReal_pow hx]
  · simp [ENNReal.ofReal_of_nonpos hx.le]

theorem pow_two_rpow_half (x : ℝ≥0∞) : (x ^ 2) ^ (1 / 2 : ℝ) = x := by
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

theorem parabolicCylinder_mono {r R : ℝ} (hr : 0 ≤ r) (h : r ≤ R) (c : ℝ × (Fin d → ℝ)) :
    parabolicCylinderL2 r c ⊆ parabolicCylinderL2 R c := by
  rintro w ⟨⟨h1, h2⟩, h3⟩
  refine ⟨⟨h1, h2.trans_le (by gcongr)⟩, ?_⟩
  exact lt_of_lt_of_le h3 h

/-- **(5) in squared form.** If (1) of Theorem 4.3.1 holds on all cylinders `Q_r(c)` with
constants `A, B` and `ν ≥ 1`, then `((F_{ij})^♯)² ≤ A 𝕄(|f|²) + B 𝕄(|F|²)`. -/
theorem cylSharpV_sq_le {F : Fin d → Fin d → ℝ × (Fin d → ℝ) → ℂ} {f : ℝ × (Fin d → ℝ) → ℂ}
    (hF : ∀ i j, MemLp (F i j) 2 volume) (hf : MemLp f 2 volume) {A B ν : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hν : 1 ≤ ν)
    (hosc : ∀ r : ℝ, 0 < r → ∀ c : ℝ × (Fin d → ℝ),
      ⨍ w in parabolicCylinderL2 r c, hessNorm (fun i j w => F i j w -
          ⨍ v in parabolicCylinderL2 r c, F i j v) w ^ 2 ≤
        A * (⨍ w in parabolicCylinderL2 (ν * r) c, ‖f w‖ ^ 2) +
          B * ⨍ w in parabolicCylinderL2 (ν * r) c, hessNorm F w ^ 2)
    (i j : Fin d) (z : ℝ × (Fin d → ℝ)) :
    cylSharpV (F i j) z ^ 2 ≤ ENNReal.ofReal A * cylMaximalV (fun w => ‖f w‖ ^ 2) z +
      ENNReal.ofReal B * cylMaximalV (fun w => hessNorm F w ^ 2) z := by
  set S := ENNReal.ofReal A * cylMaximalV (fun w => ‖f w‖ ^ 2) z +
      ENNReal.ofReal B * cylMaximalV (fun w => hessNorm F w ^ 2) z
  suffices h : cylSharpV (F i j) z ≤ S ^ (1 / 2 : ℝ) by
    calc cylSharpV (F i j) z ^ 2 ≤ (S ^ (1 / 2 : ℝ)) ^ 2 := by gcongr
      _ = S := sq_rpow_half S
  refine iSup₂_le fun r hr => iSup₂_le fun c hz => ?_
  set P := parabolicCylinderL2 r c
  have hP0 := volume_parabolicCylinder_ne_zero c hr
  have hPt := volume_parabolicCylinder_ne_top c hr
  have : IsFiniteMeasure (volume.restrict P) := isFiniteMeasure_restrict.2 hPt
  set m := fun i j => ⨍ v in P, F i j v
  set H := hessNorm (fun i j w => F i j w - m i j)
  have hGL : ∀ i j, MemLp (fun w => F i j w - m i j) 2 (volume.restrict P) := fun i j =>
    ((hF i j).restrict P).sub (memLp_const _)
  have hHL : MemLp H 2 (volume.restrict P) := memLp_hessNorm hGL
  have hH1 : IntegrableOn H P := hHL.integrable one_le_two
  have hH2 : IntegrableOn (fun w => H w ^ 2) P := hHL.integrable_sq
  have hrν : 0 < ν * r := by positivity
  have hz' : z ∈ parabolicCylinderL2 (ν * r) c :=
    parabolicCylinder_mono hr.le (by nlinarith) c hz
  -- step 1: the mean oscillation of an entry is bounded by that of the matrix
  have s1 : ⨍⁻ w in P, ‖F i j w - m i j‖ₑ ≤ ENNReal.ofReal (⨍ w in P, H w) := by
    rw [ofReal_setAverage hH1 (ae_of_all _ fun w => Real.sqrt_nonneg _), setLAverage_eq]
    gcongr with w
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (norm_entry_le_hessNorm (fun i j w => F i j w - m i j) w i j)
  -- step 2: averages of `|f|²` and `|F|²` over `Q_{νr}(c)` are bounded by maximal functions
  have hm1 : ENNReal.ofReal (⨍ w in parabolicCylinderL2 (ν * r) c, ‖f w‖ ^ 2) ≤
      cylMaximalV (fun w => ‖f w‖ ^ 2) z := by
    refine le_trans (le_of_eq ?_) (setLAverage_le_cylMaximalV _ hrν hz')
    rw [ofReal_setAverage (integrable_norm_sq (hf.restrict _))
      (ae_of_all _ fun w => sq_nonneg _), setLAverage_eq]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
  have hm2 : ENNReal.ofReal (⨍ w in parabolicCylinderL2 (ν * r) c, hessNorm F w ^ 2) ≤
      cylMaximalV (fun w => hessNorm F w ^ 2) z := by
    refine le_trans (le_of_eq ?_) (setLAverage_le_cylMaximalV _ hrν hz')
    rw [ofReal_setAverage ((memLp_hessNorm hF).restrict _).integrable_sq
      (ae_of_all _ fun w => sq_nonneg _), setLAverage_eq]
    congr 1
    refine lintegral_congr fun w => ?_
    rw [Real.eNorm_of_nonneg (sq_nonneg _)]
  -- step 3: combine
  have avg0 : ∀ g : ℝ × (Fin d → ℝ) → ℝ, (∀ w, 0 ≤ g w) →
      0 ≤ ⨍ w in parabolicCylinderL2 (ν * r) c, g w := fun g hg => by
    rw [setAverage_eq, smul_eq_mul]
    exact mul_nonneg (inv_nonneg.2 measureReal_nonneg) (integral_nonneg hg)
  have s2 : ENNReal.ofReal (⨍ w in P, H w) ^ 2 ≤ S := by
    refine (ofReal_sq_le _).trans ((ENNReal.ofReal_le_ofReal
      ((sq_setAverage_le hP0 hPt hH1 hH2).trans (hosc r hr c))).trans ?_)
    rw [ENNReal.ofReal_add (mul_nonneg hA (avg0 _ fun w => sq_nonneg _))
      (mul_nonneg hB (avg0 _ fun w => sq_nonneg _)), ENNReal.ofReal_mul hA,
      ENNReal.ofReal_mul hB]
    exact add_le_add (mul_le_mul' le_rfl hm1) (mul_le_mul' le_rfl hm2)
  calc ⨍⁻ w in P, ‖F i j w - ⨍ v in P, F i j v‖ₑ ≤ ENNReal.ofReal (⨍ w in P, H w) := s1
    _ = (ENNReal.ofReal (⨍ w in P, H w) ^ 2) ^ (1 / 2 : ℝ) := (pow_two_rpow_half _).symm
    _ ≤ S ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow s2 (by norm_num)

end ReactionDiffusionLib.Krylov.Ch04b

end
